import Cattrace.Bicategory.Monoidal.NecklaceSigma.SwapWindowIndependence.Bricks

/-!
# D7b (frozen stubs, text protocol): the block braids of a window and the QS.2 identities between the two standard windows

Part `Cattrace.Bicategory.Monoidal.NecklaceSigma.SwapWindowIndependence.StepsD7b` of the head `SwapWindowIndependence` (node B,
`swapCellSp_comp_swapCellSp` = D7; G2 hand cb, 2026-11-17). Quasistrict setting (`attribute [local instance] MonoidalBicategory.strict
MonoidalBicategory.isGrayMonoid`): 1-cell composition strictly associative (`Bicategory.Strict.assoc`, the `Category B` instance
`StrictBicategory.category`), `tensorObj_assoc`, `unit_tensorObj` on objects, the cubical strictness of `⊗` on 1-cells
(`tensorHom_comp_id_tensorHom`, `tensorHom_id_comp_tensorHom`, `id_tensorHom_comp`, `tensorHom_assoc`, `id_tensorHom_id`, `id_tensorHom_eqToHom`,
`eqToHom_tensorHom_id`, `lunit_eqToHom`), the QS.2 fields `braid_natural_id_fst`/`braid_natural_id_snd` and the symmetric class's
`braid_braid_eq_id : braid X Y ≫ braid Y X = 𝟙 _` (`Cattrace.Bicategory.Monoidal.Quasistrict`, from `syllepsis_symmetry`). Letters: `X₁ = tS (inputs e₁)`, `X₂ = tS (inputs e₂)`, `R = tS ρ`,
`X₁' = tS (outputs e₁)`, `X₂' = tS (outputs e₂)`, `f = cell e₁`, `g = cell e₂`, `ĝ = placed e₂ ρ = cast ≫ (g ⊗ 𝟙 R) ≫ cast`.
READ-ONLY: statements frozen; proof texts come to the G2 lead and are pasted by cb (sorry lines replaced, private helpers allowed).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.MonoidalBicategory.NecklaceSigma

open Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory Cattrace.BraidedMonoidalBicategory
open scoped Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {n m : ℕ} {r : Routing n m}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- **The block braid of the inputs** on the window arrangements: `b_{X₁,X₂}` under the rest, `windowIn e₁ e₂ ρ ⟶ windowIn e₂ e₁ ρ`, in the
cell form of `IsBraidWord.blockBraid` (`ρ₀ = []`). -/
def blockBraidIn (I : Interp r B) (e₁ e₂ : Ev n) (ρ : List (Strand m)) :
    tensorStrands I.obj (windowIn (r := r) e₁ e₂ ρ) ⟶ tensorStrands I.obj (windowIn (r := r) e₂ e₁ ρ) :=
  eqToHom (tensorStrands_block I.obj (r.inputs e₁) (r.inputs e₂) ρ) ≫
    (𝟙 (tensorStrands I.obj []) ⊗ₘ
      (braid (tensorStrands I.obj (r.inputs e₁)) (tensorStrands I.obj (r.inputs e₂)) ⊗ₘ 𝟙 (tensorStrands I.obj ρ))) ≫
    eqToHom (tensorStrands_block I.obj (r.inputs e₂) (r.inputs e₁) ρ).symm

/-- **The block braid of the outputs**: `b_{X₁',X₂'}` under the rest, `windowOut e₁ e₂ ρ ⟶ windowOut e₂ e₁ ρ`. -/
def blockBraidOut (I : Interp r B) (e₁ e₂ : Ev n) (ρ : List (Strand m)) :
    tensorStrands I.obj (windowOut (r := r) e₁ e₂ ρ) ⟶ tensorStrands I.obj (windowOut (r := r) e₂ e₁ ρ) :=
  eqToHom (tensorStrands_block I.obj (r.outputs e₁) (r.outputs e₂) ρ) ≫
    (𝟙 (tensorStrands I.obj []) ⊗ₘ
      (braid (tensorStrands I.obj (r.outputs e₁)) (tensorStrands I.obj (r.outputs e₂)) ⊗ₘ 𝟙 (tensorStrands I.obj ρ))) ≫
    eqToHom (tensorStrands_block I.obj (r.outputs e₂) (r.outputs e₁) ρ).symm

/-- The block braid of the inputs is a braid word: `Cattrace.MonoidalBicategory.NecklaceSigma.IsBraidWord.blockBraid I.obj [] (inputs e₁)
(inputs e₂) ρ _ _` (the two casts are the ones of the definition; `[] ++ l = l` definitionally). -/
theorem blockBraidIn_isBraidWord (I : Interp r B) (e₁ e₂ : Ev n) (ρ : List (Strand m)) :
    IsBraidWord I.obj (blockBraidIn I e₁ e₂ ρ) :=
  Cattrace.MonoidalBicategory.NecklaceSigma.IsBraidWord.blockBraid I.obj [] (r.inputs e₁) (r.inputs e₂) ρ _ _

/-- The block braid of the outputs is a braid word (`IsBraidWord.blockBraid` at the outputs). -/
theorem blockBraidOut_isBraidWord (I : Interp r B) (e₁ e₂ : Ev n) (ρ : List (Strand m)) :
    IsBraidWord I.obj (blockBraidOut I e₁ e₂ ρ) :=
  Cattrace.MonoidalBicategory.NecklaceSigma.IsBraidWord.blockBraid I.obj [] (r.outputs e₁) (r.outputs e₂) ρ _ _

/-! #### Private helpers of D7b (G4 hand F1, text protocol for G2): the flat forms of the three-fold tensors, the two QS.2 cores, and the
two identities over variable objects (every list object a variable with its cast equation, so that `subst` removes the carrier's casts). -/

/-- (F1) `𝟙 X ⊗ (g ⊗ 𝟙 R)` in the flat form `(𝟙 X ⊗ g) ⊗ 𝟙 R` between the associativity casts (`tensorHom_assoc`). -/
private theorem id_tensor_tensor_id_flat_g4 (X : B) {Y Y' : B} (g : Y ⟶ Y') (R : B) :
    𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 R) =
      eqToHom (tensorObj_assoc X Y R).symm ≫ ((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 R) ≫ eqToHom (tensorObj_assoc X Y' R) := by
  rw [tensorHom_assoc]
  simp

/-- (F1) `f ⊗ 𝟙 (Y ⊗ R)` in the flat form `(f ⊗ 𝟙 Y) ⊗ 𝟙 R` between the associativity casts (`tensorHom_assoc`, `id_tensorHom_id`). -/
private theorem tensor_id_tensor_flat_g4 {X X' : B} (f : X ⟶ X') (Y R : B) :
    f ⊗ₘ 𝟙 (Y ⊗ R) =
      eqToHom (tensorObj_assoc X Y R).symm ≫ ((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ eqToHom (tensorObj_assoc X' Y R) := by
  rw [tensorHom_assoc, id_tensorHom_id]
  simp

/-- (F1) The QS.2 core of D7b₁: `b_{X₁,X₂} ≫ (g ⊗ 𝟙) ≫ (𝟙 ⊗ f) ≫ b_{X₂',X₁'} = (𝟙 ⊗ g) ≫ (f ⊗ 𝟙)` (`braid_natural_id_fst g`,
`braid_natural_id_snd f`, `braid_braid_eq_id`). -/
private theorem braid_second_core_g4 {X₁ X₂ X₁' X₂' : B} (f : X₁ ⟶ X₁') (g : X₂ ⟶ X₂') :
    braid X₁ X₂ ≫ (g ⊗ₘ 𝟙 X₁) ≫ (𝟙 X₂' ⊗ₘ f) ≫ braid X₂' X₁' = (𝟙 X₁ ⊗ₘ g) ≫ (f ⊗ₘ 𝟙 X₂') := by
  have h1 := BraidedMonoidalBicategoryHexStruct.braid_natural_id_fst (X := X₁) g
  have h2 := BraidedMonoidalBicategoryHexStruct.braid_natural_id_snd (Y := X₂') f
  rw [← reassoc_of% h1, ← reassoc_of% h2, SyllepticMonoidalBicategoryStruct.braid_braid_eq_id, Category.comp_id]

/-- (F1) The QS.2 core of D7b₂: `b_{X₁,X₂} ≫ (𝟙 ⊗ f) ≫ (g ⊗ 𝟙) ≫ b_{X₂',X₁'} = (f ⊗ 𝟙) ≫ (𝟙 ⊗ g)` (`braid_natural_id_snd f`,
`braid_natural_id_fst g`, `braid_braid_eq_id`). -/
private theorem braid_first_core_g4 {X₁ X₂ X₁' X₂' : B} (f : X₁ ⟶ X₁') (g : X₂ ⟶ X₂') :
    braid X₁ X₂ ≫ (𝟙 X₂ ⊗ₘ f) ≫ (g ⊗ₘ 𝟙 X₁') ≫ braid X₂' X₁' = (f ⊗ₘ 𝟙 X₂) ≫ (𝟙 X₁' ⊗ₘ g) := by
  have h1 := BraidedMonoidalBicategoryHexStruct.braid_natural_id_snd (Y := X₂) f
  have h2 := BraidedMonoidalBicategoryHexStruct.braid_natural_id_fst (X := X₁') g
  rw [← reassoc_of% h1, ← reassoc_of% h2, SyllepticMonoidalBicategoryStruct.braid_braid_eq_id, Category.comp_id]

/-- (F1) D7b₁ over variable objects: `P` the tensors `inputs ⊗ R` / `outputs ⊗ R`, `W` the window objects, `c` the flat casts of
`blockBraidIn/Out`; the shape is the unfolding of `windowSecond`, `blockBraidIn`, `windowFirst`, `placed`, `blockBraidOut`, bracketed as they compose. -/
private theorem windowSecond_blockBraid_gen_g4 {X₁ X₂ X₁' X₂' R P₁ P₂ P₁' P₂' W₁₂ W₂₁ W₁₂' W₂₁' : B}
    (f : X₁ ⟶ X₁') (g : X₂ ⟶ X₂')
    (hP₁ : P₁ = X₁ ⊗ R) (hP₂ : P₂ = X₂ ⊗ R) (hP₁' : P₁' = X₁' ⊗ R) (hP₂' : P₂' = X₂' ⊗ R)
    (hW₁₂ : W₁₂ = X₁ ⊗ P₂) (hW₂₁ : W₂₁ = X₂ ⊗ P₁) (hW₁₂' : W₁₂' = X₁' ⊗ P₂') (hW₂₁' : W₂₁' = X₂' ⊗ P₁')
    (c₁₂ : W₁₂ = unitObj B ⊗ ((X₁ ⊗ X₂) ⊗ R)) (c₂₁ : W₂₁ = unitObj B ⊗ ((X₂ ⊗ X₁) ⊗ R))
    (c₂₁' : W₂₁' = unitObj B ⊗ ((X₂' ⊗ X₁') ⊗ R)) (c₁₂' : W₁₂' = unitObj B ⊗ ((X₁' ⊗ X₂') ⊗ R)) :
    eqToHom hW₁₂ ≫ (𝟙 X₁ ⊗ₘ (eqToHom hP₂ ≫ (g ⊗ₘ 𝟙 R) ≫ eqToHom hP₂'.symm)) ≫ (f ⊗ₘ 𝟙 P₂') ≫ eqToHom hW₁₂'.symm =
      (eqToHom c₁₂ ≫ (𝟙 (unitObj B) ⊗ₘ (braid X₁ X₂ ⊗ₘ 𝟙 R)) ≫ eqToHom c₂₁.symm) ≫
        (eqToHom hW₂₁ ≫ (g ⊗ₘ 𝟙 P₁) ≫ (𝟙 X₂' ⊗ₘ (eqToHom hP₁ ≫ (f ⊗ₘ 𝟙 R) ≫ eqToHom hP₁'.symm)) ≫ eqToHom hW₂₁'.symm) ≫
        (eqToHom c₂₁' ≫ (𝟙 (unitObj B) ⊗ₘ (braid X₂' X₁' ⊗ₘ 𝟙 R)) ≫ eqToHom c₁₂'.symm) := by
  subst hW₁₂ hW₂₁ hW₁₂' hW₂₁' hP₁ hP₂ hP₁' hP₂'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [id_tensorHom, id_tensorHom, id_tensor_tensor_id_flat_g4, id_tensor_tensor_id_flat_g4, tensor_id_tensor_flat_g4,
    tensor_id_tensor_flat_g4]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  have hc := congrArg (fun z => z ⊗ₘ 𝟙 R) (braid_second_core_g4 f g)
  simp only [comp_tensorHom_id] at hc
  rw [reassoc_of% hc]

/-- (F1) D7b₂ over variable objects (the twin: `windowFirst` on the left, `windowSecond` in the middle). -/
private theorem windowFirst_blockBraid_gen_g4 {X₁ X₂ X₁' X₂' R P₁ P₂ P₁' P₂' W₁₂ W₂₁ W₁₂' W₂₁' : B}
    (f : X₁ ⟶ X₁') (g : X₂ ⟶ X₂')
    (hP₁ : P₁ = X₁ ⊗ R) (hP₂ : P₂ = X₂ ⊗ R) (hP₁' : P₁' = X₁' ⊗ R) (hP₂' : P₂' = X₂' ⊗ R)
    (hW₁₂ : W₁₂ = X₁ ⊗ P₂) (hW₂₁ : W₂₁ = X₂ ⊗ P₁) (hW₁₂' : W₁₂' = X₁' ⊗ P₂') (hW₂₁' : W₂₁' = X₂' ⊗ P₁')
    (c₁₂ : W₁₂ = unitObj B ⊗ ((X₁ ⊗ X₂) ⊗ R)) (c₂₁ : W₂₁ = unitObj B ⊗ ((X₂ ⊗ X₁) ⊗ R))
    (c₂₁' : W₂₁' = unitObj B ⊗ ((X₂' ⊗ X₁') ⊗ R)) (c₁₂' : W₁₂' = unitObj B ⊗ ((X₁' ⊗ X₂') ⊗ R)) :
    eqToHom hW₁₂ ≫ (f ⊗ₘ 𝟙 P₂) ≫ (𝟙 X₁' ⊗ₘ (eqToHom hP₂ ≫ (g ⊗ₘ 𝟙 R) ≫ eqToHom hP₂'.symm)) ≫ eqToHom hW₁₂'.symm =
      (eqToHom c₁₂ ≫ (𝟙 (unitObj B) ⊗ₘ (braid X₁ X₂ ⊗ₘ 𝟙 R)) ≫ eqToHom c₂₁.symm) ≫
        (eqToHom hW₂₁ ≫ (𝟙 X₂ ⊗ₘ (eqToHom hP₁ ≫ (f ⊗ₘ 𝟙 R) ≫ eqToHom hP₁'.symm)) ≫ (g ⊗ₘ 𝟙 P₁') ≫ eqToHom hW₂₁'.symm) ≫
        (eqToHom c₂₁' ≫ (𝟙 (unitObj B) ⊗ₘ (braid X₂' X₁' ⊗ₘ 𝟙 R)) ≫ eqToHom c₁₂'.symm) := by
  subst hW₁₂ hW₂₁ hW₁₂' hW₂₁' hP₁ hP₂ hP₁' hP₂'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [id_tensorHom, id_tensorHom, id_tensor_tensor_id_flat_g4, id_tensor_tensor_id_flat_g4, tensor_id_tensor_flat_g4,
    tensor_id_tensor_flat_g4]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  have hc := congrArg (fun z => z ⊗ₘ 𝟙 R) (braid_first_core_g4 f g)
  simp only [comp_tensorHom_id] at hc
  rw [reassoc_of% hc]

/-- **D7b₁ (stub): the QS.2 window identity.** The standard window with `e₂` first, read with the block braids of the inputs before it and
of the outputs after it, is the standard window with `e₁` first on the swapped arrangement:
`windowSecond e₁ e₂ ρ = blockBraidIn e₁ e₂ ρ ≫ windowFirst e₂ e₁ ρ ≫ blockBraidOut e₂ e₁ ρ`. PROOF (at depth `R`, every step a 1-cell equality of the
quasistrict class): unfold `windowSecond`, `windowFirst`, `placed`, `blockBraidIn/Out`; the `𝟙 (tS []) ⊗ −` factor is the identity on 1-cells up to the
unit casts (`lunit_eqToHom`/`id_tensorHom_eqToHom`: `𝟙 (unitObj B) ⊗ₘ x = eqToHom _ ≫ x ≫ eqToHom _`); bring every factor to the flat objects
`X₁ ⊗ (X₂ ⊗ R)` etc. by `tensorHom_assoc`, `tensorStrands_append`, `tensorObj_assoc` and the cubical lemmas (`tensorHom_comp_id_tensorHom`,
`tensorHom_id_comp_tensorHom`, `id_tensorHom_comp`), so that both sides are composites of `(f ⊗ 𝟙 X₂) ⊗ 𝟙 R`, `(𝟙 X₁' ⊗ g) ⊗ 𝟙 R`,
`(b_{X₁,X₂}) ⊗ 𝟙 R`, … between casts; then on the first two factors (the rest `⊗ 𝟙 R` carried along by `tensorHom_id_comp_tensorHom`):
`b_{X₁,X₂} ≫ (g ⊗ 𝟙 X₁) = (𝟙 X₁ ⊗ g) ≫ b_{X₁,X₂'}` (`braid_natural_id_fst g`), `b_{X₁,X₂'} ≫ (𝟙 X₂' ⊗ f) = (f ⊗ 𝟙 X₂') ≫ b_{X₁',X₂'}`
(`braid_natural_id_snd f`), `b_{X₁',X₂'} ≫ b_{X₂',X₁'} = 𝟙` (`braid_braid_eq_id`), leaving `(𝟙 X₁ ⊗ g) ≫ (f ⊗ 𝟙 X₂')` = `windowSecond`'s core;
casts by `eqToHom_trans`/proof irrelevance. -/
theorem windowSecond_eq_blockBraid (I : Interp r B) (e₁ e₂ : Ev n) (ρ : List (Strand m)) :
    windowSecond I e₁ e₂ ρ = blockBraidIn I e₁ e₂ ρ ≫ windowFirst I e₂ e₁ ρ ≫ blockBraidOut I e₂ e₁ ρ := by
  exact windowSecond_blockBraid_gen_g4 (I.cell e₁) (I.cell e₂)
    (tensorStrands_append I.obj (r.inputs e₁) ρ) (tensorStrands_append I.obj (r.inputs e₂) ρ)
    (tensorStrands_append I.obj (r.outputs e₁) ρ) (tensorStrands_append I.obj (r.outputs e₂) ρ)
    (tensorStrands_append I.obj (r.inputs e₁) (r.inputs e₂ ++ ρ)) (tensorStrands_append I.obj (r.inputs e₂) (r.inputs e₁ ++ ρ))
    (tensorStrands_append I.obj (r.outputs e₁) (r.outputs e₂ ++ ρ)) (tensorStrands_append I.obj (r.outputs e₂) (r.outputs e₁ ++ ρ))
    (tensorStrands_block I.obj (r.inputs e₁) (r.inputs e₂) ρ) (tensorStrands_block I.obj (r.inputs e₂) (r.inputs e₁) ρ)
    (tensorStrands_block I.obj (r.outputs e₂) (r.outputs e₁) ρ) (tensorStrands_block I.obj (r.outputs e₁) (r.outputs e₂) ρ)

/-- **D7b₂ (stub): the twin.** `windowFirst e₁ e₂ ρ = blockBraidIn e₁ e₂ ρ ≫ windowSecond e₂ e₁ ρ ≫ blockBraidOut e₂ e₁ ρ`. PROOF: as D7b₁ with
`b_{X₁,X₂} ≫ (𝟙 X₂ ⊗ f) = (f ⊗ 𝟙 X₂) ≫ b_{X₁',X₂}` (`braid_natural_id_snd f`), `b_{X₁',X₂} ≫ (g ⊗ 𝟙 X₁') = (𝟙 X₁' ⊗ g) ≫ b_{X₁',X₂'}`
(`braid_natural_id_fst g`), `b_{X₁',X₂'} ≫ b_{X₂',X₁'} = 𝟙` (`braid_braid_eq_id`), leaving `(f ⊗ 𝟙 X₂) ≫ (𝟙 X₁' ⊗ g)` = `windowFirst`'s core. -/
theorem windowFirst_eq_blockBraid (I : Interp r B) (e₁ e₂ : Ev n) (ρ : List (Strand m)) :
    windowFirst I e₁ e₂ ρ = blockBraidIn I e₁ e₂ ρ ≫ windowSecond I e₂ e₁ ρ ≫ blockBraidOut I e₂ e₁ ρ := by
  exact windowFirst_blockBraid_gen_g4 (I.cell e₁) (I.cell e₂)
    (tensorStrands_append I.obj (r.inputs e₁) ρ) (tensorStrands_append I.obj (r.inputs e₂) ρ)
    (tensorStrands_append I.obj (r.outputs e₁) ρ) (tensorStrands_append I.obj (r.outputs e₂) ρ)
    (tensorStrands_append I.obj (r.inputs e₁) (r.inputs e₂ ++ ρ)) (tensorStrands_append I.obj (r.inputs e₂) (r.inputs e₁ ++ ρ))
    (tensorStrands_append I.obj (r.outputs e₁) (r.outputs e₂ ++ ρ)) (tensorStrands_append I.obj (r.outputs e₂) (r.outputs e₁ ++ ρ))
    (tensorStrands_block I.obj (r.inputs e₁) (r.inputs e₂) ρ) (tensorStrands_block I.obj (r.inputs e₂) (r.inputs e₁) ρ)
    (tensorStrands_block I.obj (r.outputs e₂) (r.outputs e₁) ρ) (tensorStrands_block I.obj (r.outputs e₁) (r.outputs e₂) ρ)

end Cattrace.MonoidalBicategory.NecklaceSigma
