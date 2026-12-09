import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.PaperWord

/-!
# The core-instance encoding kit, layer P (module 5): block braid letters are braid words (`braid_word`, block case)

A paper letter `𝟙 … ⊗ₘ (casts ≫ (braid (paperObj σ₁) (paperObj σ₂) ⊗ₘ 𝟙 (paperObj R)) ≫ casts)` — two blocks of strands crossing
under `lower`, with the rest `R` above — is a braid word of the carrier: the carrier's `IsBraidWord.blockBraid` after the inner-unit
and nesting casts. Node `lem_necklace_sigma_core_instance_kit`; v4.1 (e).
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
  Cattrace.BraidedMonoidalBicategory
open scoped Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {n m : ℕ}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The wrappers `𝟙 (obj s₁) ⊗ₘ (𝟙 (obj s₂) ⊗ₘ (… ⊗ₘ f))` of the strands `lower` around a 1-cell between nonempty stackings. -/
def nestPaper (obj : Strand m → B) : (lower : List (Strand m)) → {σ τ : List (Strand m)} → σ ≠ [] → τ ≠ [] →
    (paperObj obj σ ⟶ paperObj obj τ) → (paperObj obj (lower ++ σ) ⟶ paperObj obj (lower ++ τ))
  | [], _, _, _, _, f => f
  | s :: lower, _, _, hσ, hτ, f =>
    whiskerNest obj s (List.append_ne_nil_of_right_ne_nil lower hσ) (List.append_ne_nil_of_right_ne_nil lower hτ)
      (nestPaper obj lower hσ hτ f)

/-- The paper's word of a concatenation is the tensor of the words (strict unit and associativity), the right part nonempty. -/
theorem paperObj_append (obj : Strand m → B) : ∀ (lower : List (Strand m)) {σ : List (Strand m)} (_hσ : σ ≠ []),
    paperObj obj (lower ++ σ) = paperObj obj lower ⊗ paperObj obj σ
  | [], σ, _ => (unit_tensorObj _).symm
  | [s], σ, hσ => paperObj_cons obj s hσ
  | s :: t :: lower, σ, hσ => by
    rw [List.cons_append, paperObj_cons obj s (List.append_ne_nil_of_right_ne_nil _ hσ), paperObj_append obj (t :: lower) hσ]
    exact (tensorObj_assoc _ _ _).symm

/-- `nestPaper` collapsed to one wrapper by the stacking `lower` (`tensorHom_assoc`, `id_tensorHom_id`). -/
theorem nestPaper_eq (obj : Strand m → B) : ∀ (lower : List (Strand m)) {σ τ : List (Strand m)} (hσ : σ ≠ []) (hτ : τ ≠ [])
    (f : paperObj obj σ ⟶ paperObj obj τ),
    nestPaper obj lower hσ hτ f =
      eqToHom (paperObj_append obj lower hσ) ≫ (𝟙 (paperObj obj lower) ⊗ₘ f) ≫ eqToHom (paperObj_append obj lower hτ).symm
  | [], σ, τ, hσ, hτ, f => by
    rw [nestPaper, id_tensorHom_unit]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
  | [s], σ, τ, hσ, hτ, f => by
    rw [nestPaper, nestPaper, whiskerNest_eq]
  | s :: t :: lower, σ, τ, hσ, hτ, f => by
    rw [nestPaper, whiskerNest_eq, nestPaper_eq obj (t :: lower) hσ hτ f, id_tensorHom_comp, id_tensorHom_comp, id_tensorHom_eqToHom,
      id_tensorHom_eqToHom, ← id_tensorHom_id (obj s) (paperObj obj (t :: lower)), tensorHom_assoc]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- The block braiding transported along equalities of its four objects. -/
theorem braid_block_transport {L L' S₁ S₁' S₂ S₂' R R' : B} (hL : L = L') (h₁ : S₁ = S₁') (h₂ : S₂ = S₂') (hR : R = R') :
    𝟙 L ⊗ₘ (braid S₁ S₂ ⊗ₘ 𝟙 R) =
      eqToHom (by rw [hL, h₁, h₂, hR]) ≫ (𝟙 L' ⊗ₘ (braid S₁' S₂' ⊗ₘ 𝟙 R')) ≫ eqToHom (by rw [hL, h₁, h₂, hR]) := by
  subst hL h₁ h₂ hR; simp

/-- `braid_word`, BLOCK case: the paper's block braid letter — two nonempty blocks `σ₁`, `σ₂` crossing, the rest `R` above, under
the strands `lower`, with its regrouping casts `h₁`, `h₂` (strict associativity, `by simp only [paperObj, nestTop, tensorObj_assoc]`) —
is a braid word of the carrier (`IsBraidWord.blockBraid`). -/
theorem isBraidWord_block (obj : Strand m → B) (lower σ₁ σ₂ R : List (Strand m)) (hσ₁ : σ₁ ≠ []) (hσ₂ : σ₂ ≠ [])
    (h₁ : paperObj obj (σ₁ ++ (σ₂ ++ R)) = (paperObj obj σ₁ ⊗ paperObj obj σ₂) ⊗ paperObj obj R)
    (h₂ : (paperObj obj σ₂ ⊗ paperObj obj σ₁) ⊗ paperObj obj R = paperObj obj (σ₂ ++ (σ₁ ++ R))) :
    IsBraidWord obj (eqToHom (paperObj_eq_tensorStrands obj (lower ++ (σ₁ ++ (σ₂ ++ R)))).symm ≫
      nestPaper obj lower (List.append_ne_nil_of_left_ne_nil hσ₁ _) (List.append_ne_nil_of_left_ne_nil hσ₂ _)
        (eqToHom h₁ ≫ (braid (paperObj obj σ₁) (paperObj obj σ₂) ⊗ₘ 𝟙 (paperObj obj R)) ≫ eqToHom h₂) ≫
      eqToHom (paperObj_eq_tensorStrands obj (lower ++ (σ₂ ++ (σ₁ ++ R))))) := by
  rw [nestPaper_eq, id_tensorHom_comp, id_tensorHom_comp, id_tensorHom_eqToHom, id_tensorHom_eqToHom,
    braid_block_transport (paperObj_eq_tensorStrands obj lower) (paperObj_eq_tensorStrands obj σ₁)
      (paperObj_eq_tensorStrands obj σ₂) (paperObj_eq_tensorStrands obj R)]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  exact IsBraidWord.blockBraid obj lower σ₁ σ₂ R _ _


/-- `braid_word_block lower σ₁ σ₂ R`: the `hf` of a `brd` letter whose text is the paper's block braid of the strand blocks `σ₁`, `σ₂`
(nonempty literals) under the strands `lower`, with the rest `R` above — its regrouping associators are casts, the kit's form is
`isBraidWord_block`. For `R = []` the paper writes `braid (paperObj σ₁) (paperObj σ₂)` alone: emit the letter as
`braid … ⊗ₘ 𝟙 (paperObj obj [])` or rewrite by `tensorHom_id_unit_eq` first. -/
macro "braid_word_block" lower:term:max σ₁:term:max σ₂:term:max R:term:max : tactic =>
  `(tactic| exact isBraidWord_congr
      (by simp only [nestPaper, whiskerNest, paperObj, nestTop, List.append_eq, List.cons_append, List.nil_append, List.singleton_append,
        assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, eqToHom_tensorHom_id, Category.assoc, eqToHom_trans,
        eqToHom_trans_assoc])
      (isBraidWord_block _ $lower $σ₁ $σ₂ $R (by decide) (by decide)
        (by simp only [paperObj, nestTop, List.cons_append, List.nil_append, List.singleton_append, tensorObj_assoc])
        (by simp only [paperObj, nestTop, List.cons_append, List.nil_append, List.singleton_append, tensorObj_assoc])))


/-- `braid_word_block_top lower σ₁ σ₂`: the `hf` of a `brd` letter whose text is the paper's block braid of the two TOP blocks `σ₁`, `σ₂`
(nothing above them): the bare `braid (paperObj σ₁) (paperObj σ₂)` with its associators, under the strands `lower`. The kit's form is
`isBraidWord_block` with `R = []` (`braid ⊗ₘ 𝟙 (paperObj obj [])`, `tensorHom_id_unit_eq`); the casts are merged at default transparency
(`paperObj obj []` ≡ `unitObj B` ≡ `tensorStrands obj []`). G3 LB's working recipe (2026-11-17 22:09Z). Round 4 (2026-11-18, G1 LC's
LOWER = [] residual): `eqToHom_trans`/`eqToHom_trans_assoc` in the simp set, so that casts merging INSIDE a whisker (`𝟙 X ⊗ₘ (eqToHom ≫ (𝟙 Y ⊗ₘ eqToHom))`,
the nested regrouping of the target) are folded by `id_tensorHom_eqToHom` before the `erw` passes. -/
macro "braid_word_block_top" lower:term:max σ₁:term:max σ₂:term:max : tactic =>
  `(tactic| (refine isBraidWord_congr ?_ (isBraidWord_block _ $lower $σ₁ $σ₂ [] (by decide) (by decide)
                 (by simp only [paperObj, nestTop, List.append_eq, List.cons_append, List.nil_append, List.singleton_append, List.append_nil, tensorObj_assoc, tensorObj_unit])
                 (by simp only [paperObj, nestTop, List.append_eq, List.cons_append, List.nil_append, List.singleton_append, List.append_nil, tensorObj_assoc, tensorObj_unit]))
             simp only [nestPaper, whiskerNest, paperObj, nestTop, List.append_eq, List.cons_append, List.nil_append, List.singleton_append, List.append_nil, id_tensorHom_eqToHom, eqToHom_tensorHom_id, assoc_eqToHom, assocInv_eqToHom, tensorHom_id_unit_eq, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
             repeat erw [eqToHom_trans_assoc]
             repeat erw [eqToHom_trans]
             repeat erw [eqToHom_refl]
             repeat erw [Category.id_comp]
             repeat erw [Category.comp_id]))

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
