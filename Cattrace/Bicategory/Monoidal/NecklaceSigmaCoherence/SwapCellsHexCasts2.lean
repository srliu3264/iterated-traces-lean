import Cattrace.Bicategory.Monoidal.NecklaceSigmaCoherence.SwapCellsHexCasts

/-!
# Coherence of Σ-galleries, hexagon kit 2: the tools of the window normalizations

PART module of `Cattrace.Bicategory.Monoidal.NecklaceSigmaCoherence` (G2 hand et, 2026-11-17), after `SwapCellsHexCasts`: the generic lemmas
the six window normalizations use (none mentions a window): the standard swap with rest `υ ++ ρ` as the interchanger with the split block
(`castConj_standardSwap_append`), the depth-`[]` letter (`blockLetter_nil`, the unit factor removed by `id_tensorHom_of_eq_unit`), the event under
a block as the box under the block (`deepBlock_eq`, G1 `box_under_block_assoc`/`box_under_block_conj`), D2 as a cast-conjugacy
(`castConj_swap_conj`, its cast partners), the whisker flattenings `castConj_whisker_outer`/`castConj_whisker_split`, the cast absorptions
into `𝟙 A ⊗ −`, the event under two blocks as the box under both (`deepBlock₂_eq`, G1 under a block `box_under_two_blocks`). Cited by et's W₁/W₂/V₂ (`SwapCells`) and lv's W₃/V₁/V₃ (`stubs/HexWindows.lean`).
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open Cattrace.BraidedMonoidalBicategory Cattrace.SyllepticMonoidalBicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {n m : ℕ} {r : Routing n m}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

section HexTools

/-! ### The tools of the window normalizations -/

/-- The swap with a block of equal 1-cells: cast-conjugate (the library's `CastConj.blockInterchange_inv_congr`, second block only). -/
theorem castConj_blockInterchange_inv_of_eq {X X' Y Y' : B} (f : X ⟶ X') {k k' : Y ⟶ Y'} (hk : k = k') :
    CastConj (blockInterchange f k').inv (blockInterchange f k).inv := by
  subst hk; exact CastConj.refl _

/-- **The standard swap with the rest `υ ++ ρ`, as the interchanger with the block `cell e₂ ⊗ 𝟙 (ts υ ⊗ ts ρ)`**: `castConj_standardSwap`
with the rest's `tensorStrands_append` cast absorbed (`tensorHom_id_congr`, N4). -/
theorem castConj_standardSwap_append (I : Interp r B) (e₁ e₂ : Ev n) (υ ρ : List (Strand m)) :
    CastConj
      (eqToHom ((windowIn_eq I e₁ e₂ (υ ++ ρ)).trans (congrArg (tensorStrands I.obj (r.inputs e₁) ⊗ ·)
          (congrArg (tensorStrands I.obj (r.inputs e₂) ⊗ ·) (tensorStrands_append I.obj υ ρ)))) ◁
        ((blockInterchange (I.cell e₁) (I.cell e₂ ⊗ₘ 𝟙 (tensorStrands I.obj υ ⊗ tensorStrands I.obj ρ))).inv ▷
          eqToHom ((windowOut_eq I e₁ e₂ (υ ++ ρ)).trans (congrArg (tensorStrands I.obj (r.outputs e₁) ⊗ ·)
            (congrArg (tensorStrands I.obj (r.outputs e₂) ⊗ ·) (tensorStrands_append I.obj υ ρ)))).symm))
      (standardSwap I e₁ e₂ (υ ++ ρ)) := by
  have h1 := castConj_standardSwap I e₁ e₂ (υ ++ ρ)
  have h2 := castConj_blockInterchange_inv_of_eq (I.cell e₁) (tensorHom_id_congr (I.cell e₂) (tensorStrands_append I.obj υ ρ))
  have h3 := CastConj.congr_eqToHom (CastConj.refl _)
    (blockInterchange_inv_eqToHom_conj (I.cell e₁) (congrArg (tensorStrands I.obj (r.inputs e₂) ⊗ ·) (tensorStrands_append I.obj υ ρ))
      (I.cell e₂ ⊗ₘ 𝟙 (tensorStrands I.obj υ ⊗ tensorStrands I.obj ρ))
      (congrArg (tensorStrands I.obj (r.outputs e₂) ⊗ ·) (tensorStrands_append I.obj υ ρ)).symm)
  -- h2.symm : CastConj (Σ_{cast ≫ k ≫ cast}) Σ_{k ⊗ 𝟙 ts(υ++ρ)};  h3 : CastConj (eqToHom ◁ (Σ_k ▷ eqToHom)) (Σ_{cast ≫ k ≫ cast})
  have h4 := ((h2.trans h3).whiskerRight (eqToHom (windowOut_eq I e₁ e₂ (υ ++ ρ)).symm)).whiskerLeft
    (eqToHom (windowIn_eq I e₁ e₂ (υ ++ ρ)))
  refine h1.trans (h4.trans ?_)
  exact ((castConj_whisker_assoc _ _ _).symm).trans
    (((castConj_eqToHom_whiskerLeft_eqToHom_whiskerLeft _ _ _).whiskerRight _).trans
      ((castConj_whisker_assoc _ _ _).trans
        ((castConj_whiskerRight_eqToHom_whiskerRight_eqToHom _ _ _).whiskerLeft _)))

/-- `ts(υ ++ (in e ++ ρ')) = ts υ ⊗ (ts(in e) ⊗ ts ρ')`. -/
theorem windowIn_eq_block (I : Interp r B) (e : Ev n) (υ ρ' : List (Strand m)) :
    tensorStrands I.obj (υ ++ (r.inputs e ++ ρ')) =
      tensorStrands I.obj υ ⊗ (tensorStrands I.obj (r.inputs e) ⊗ tensorStrands I.obj ρ') :=
  (tensorStrands_append I.obj _ _).trans (congrArg (tensorStrands I.obj υ ⊗ ·) (tensorStrands_append I.obj _ _))

/-- `ts(υ ++ (out e ++ ρ')) = ts υ ⊗ (ts(out e) ⊗ ts ρ')`. -/
theorem windowOut_eq_block (I : Interp r B) (e : Ev n) (υ ρ' : List (Strand m)) :
    tensorStrands I.obj (υ ++ (r.outputs e ++ ρ')) =
      tensorStrands I.obj υ ⊗ (tensorStrands I.obj (r.outputs e) ⊗ tensorStrands I.obj ρ') :=
  (tensorStrands_append I.obj _ _).trans (congrArg (tensorStrands I.obj υ ⊗ ·) (tensorStrands_append I.obj _ _))

/-- `𝟙 X ⊗ₘ k` for `X` equal to the unit (e.g. `tensorStrands obj []`): `k` between the unit casts (`id_tensorHom`). -/
theorem id_tensorHom_of_eq_unit {X Y Y' : B} (hX : X = unitObj B) (k : Y ⟶ Y') :
    𝟙 X ⊗ₘ k = eqToHom (show X ⊗ Y = Y by rw [hX]; exact unit_tensorObj Y) ≫ k ≫
      eqToHom (show Y' = X ⊗ Y' by rw [hX]; exact (unit_tensorObj Y').symm) := by
  subst hX; exact id_tensorHom k

/-- The block letter at depth `[]`: the braid `b_{σ₁,σ₂} ⊗ 𝟙` between the arrangement casts (the unit factor removed, `id_tensorHom`). -/
theorem blockLetter_nil (obj : Strand m → B) (σ₁ σ₂ ρ : List (Strand m)) :
    blockLetter obj [] σ₁ σ₂ ρ =
      eqToHom ((blockLetter_eq obj [] σ₁ σ₂ ρ).trans (unit_tensorObj _)) ≫
        (braid (tensorStrands obj σ₁) (tensorStrands obj σ₂) ⊗ₘ 𝟙 (tensorStrands obj ρ)) ≫
        eqToHom ((unit_tensorObj _).symm.trans (blockLetter_eq obj [] σ₂ σ₁ ρ).symm) := by
  unfold blockLetter
  rw [id_tensorHom_of_eq_unit (X := tensorStrands obj []) rfl]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- G1 reassociated: the conjugated box followed by any 1-cell. -/
theorem box_under_block_assoc {U C C' R T : B} (h₀ : C ⟶ C') (t : (U ⊗ C') ⊗ R ⟶ T) :
    (braid U C ⊗ₘ 𝟙 R) ≫ eqToHom (tensorObj_assoc C U R) ≫ (h₀ ⊗ₘ 𝟙 (U ⊗ R)) ≫ eqToHom (tensorObj_assoc C' U R).symm ≫
        (braid C' U ⊗ₘ 𝟙 R) ≫ t =
      eqToHom (tensorObj_assoc U C R) ≫ (𝟙 U ⊗ₘ (h₀ ⊗ₘ 𝟙 R)) ≫ eqToHom (tensorObj_assoc U C' R).symm ≫ t := by
  have h := congrArg (· ≫ t) (box_under_block h₀)
  simpa only [Bicategory.Strict.assoc] using h

/-- **The event under a block is the box under the block**: `deepBlock I e υ ρ' = cast ≫ (𝟙 (ts υ) ⊗ (cell e ⊗ 𝟙 (ts ρ'))) ≫ cast` (G1). -/
theorem deepBlock_eq (I : Interp r B) (e : Ev n) (υ ρ' : List (Strand m)) :
    deepBlock I e υ ρ' =
      eqToHom (windowIn_eq_block I e υ ρ') ≫ (𝟙 (tensorStrands I.obj υ) ⊗ₘ (I.cell e ⊗ₘ 𝟙 (tensorStrands I.obj ρ'))) ≫
        eqToHom (windowOut_eq_block I e υ ρ').symm := by
  unfold deepBlock placed
  rw [blockLetter_nil, blockLetter_nil, tensorHom_id_congr (I.cell e) (tensorStrands_append I.obj υ ρ')]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rw [box_under_block_assoc]
  simp only [eqToHom_trans, eqToHom_trans_assoc]


/-- A cast layer below `𝟙 A ⊗ β` is absorbed into the second factor: `(𝟙 A ⊗ β) ◁ (eqToHom (congrArg (A ⊗ ·) c) ◁ θ)` is
`(𝟙 A ⊗ (β ≫ eqToHom c)) ◁ θ` up to casts. -/
theorem castConj_whiskerLeft_tensor_absorb {A X Y Y' Z : B} (β : Y ⟶ Y') (c : Y' = Z) {s t : A ⊗ Z ⟶ X} (θ : s ⟶ t) :
    CastConj ((𝟙 A ⊗ₘ (β ≫ eqToHom c)) ◁ θ) ((𝟙 A ⊗ₘ β) ◁ (eqToHom (congrArg (A ⊗ ·) c) ◁ θ)) :=
  (castConj_comp_whiskerLeft _ _ θ).symm.trans
    (castConj_whiskerLeft_of_eq (by rw [id_tensorHom_comp, id_tensorHom_eqToHom]) θ)

/-- A cast layer above `𝟙 A' ⊗ β'` is absorbed into the second factor: `(θ ▷ eqToHom (congrArg (A' ⊗ ·) c)) ▷ (𝟙 A' ⊗ β')` is
`θ ▷ (𝟙 A' ⊗ (eqToHom c ≫ β'))` up to casts. -/
theorem castConj_whiskerRight_tensor_absorb {A' X Y Y' Z : B} {s t : X ⟶ A' ⊗ Y} (θ : s ⟶ t) (c : Y = Y') (β' : Y' ⟶ Z) :
    CastConj (θ ▷ (𝟙 A' ⊗ₘ (eqToHom c ≫ β'))) ((θ ▷ eqToHom (congrArg (A' ⊗ ·) c)) ▷ (𝟙 A' ⊗ₘ β')) :=
  (castConj_whiskerRight_comp θ _ _).symm.trans
    (castConj_whiskerRight_of_eq θ (by rw [id_tensorHom_comp, id_tensorHom_eqToHom]))

/-- D2 as a cast-conjugacy: the swap of `f` with `β₁ ≫ k ≫ β₂` conjugates the swap with `k` whiskered by the cast partners. -/
theorem castConj_swap_conj {A A' Y₁ Y₂ Y₃ Y₄ : B} (f : A ⟶ A') {β₁ : Y₁ ⟶ Y₂} (k : Y₂ ⟶ Y₃) {β₂ : Y₃ ⟶ Y₄}
    (hβ₁ : IsCastIso (blockInterchange f β₁)) (hβ₂ : IsCastIso (blockInterchange f β₂)) :
    CastConj (blockInterchange f (β₁ ≫ k ≫ β₂)).inv ((𝟙 A ⊗ₘ β₁) ◁ ((blockInterchange f k).inv ▷ (𝟙 A' ⊗ₘ β₂))) :=
  CastConj.congr_eqToHom (CastConj.refl _) (swap_conj_cast_partners f k hβ₁ hβ₂)

/-- G1 with the braids' casts attached to the braids: the conjugated box is the box under the block. -/
theorem box_under_block_conj {U C C' R : B} (h₀ : C ⟶ C') :
    ((braid U C ⊗ₘ 𝟙 R) ≫ eqToHom (tensorObj_assoc C U R)) ≫ (h₀ ⊗ₘ 𝟙 (U ⊗ R)) ≫
        (eqToHom (tensorObj_assoc C' U R).symm ≫ (braid C' U ⊗ₘ 𝟙 R)) =
      eqToHom (tensorObj_assoc U C R) ≫ (𝟙 U ⊗ₘ (h₀ ⊗ₘ 𝟙 R)) ≫ eqToHom (tensorObj_assoc U C' R).symm := by
  simpa only [Bicategory.Strict.assoc] using box_under_block (U := U) (R := R) h₀

/-- The braid of a block followed by a cast is a cast partner of every box. -/
theorem isCast_blockInterchange_braid_tensorHom_id_eqToHom_snd {X X' U C R Z : B} (f : X ⟶ X') (c : (C ⊗ U) ⊗ R = Z) :
    IsCastIso (blockInterchange f ((braid U C ⊗ₘ 𝟙 R) ≫ eqToHom c)) :=
  isCast_blockInterchange_comp_snd f (isCast_blockInterchange_tensorHom_id_snd_of R (isCast_blockInterchange_braid_snd f))
    (isCast_blockInterchange_eqToHom_snd f c)

/-- A cast followed by the braid of a block is a cast partner of every box. -/
theorem isCast_blockInterchange_eqToHom_braid_tensorHom_id_snd {X X' U C R Z : B} (f : X ⟶ X') (c : Z = (C ⊗ U) ⊗ R) :
    IsCastIso (blockInterchange f (eqToHom c ≫ (braid C U ⊗ₘ 𝟙 R))) :=
  isCast_blockInterchange_comp_snd f (isCast_blockInterchange_eqToHom_snd f c)
    (isCast_blockInterchange_tensorHom_id_snd_of R (isCast_blockInterchange_braid_snd f))


/-- The outer whiskerings of a window cell flattened: `U ◁ ((P ◁ (σ ▷ Q)) ▷ V)` is `(U ≫ P) ◁ (σ ▷ (Q ≫ V))` up to casts. -/
theorem castConj_whisker_outer {a b c d e f : B} (U : a ⟶ b) (P : b ⟶ c) {s t : c ⟶ d} (σ : s ⟶ t) (Q : d ⟶ e) (V : e ⟶ f) :
    CastConj ((U ≫ P) ◁ (σ ▷ (Q ≫ V))) (U ◁ ((P ◁ (σ ▷ Q)) ▷ V)) :=
  ((castConj_whisker_assoc P (σ ▷ Q) V).whiskerLeft U).trans
    ((castConj_comp_whiskerLeft U P _).symm.trans (((castConj_whiskerRight_comp σ Q V).symm).whiskerLeft (U ≫ P)))

/-- A window cell with composite whiskering 1-cells, split into its layers. -/
theorem castConj_whisker_split {a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ : B} (u₁ : a₁ ⟶ a₂) (u₂ : a₂ ⟶ a₃) (u₃ : a₃ ⟶ a₄) (u₄ : a₄ ⟶ a₅)
    {s t : a₅ ⟶ b₁} (σ : s ⟶ t) (v₁ : b₁ ⟶ b₂) (v₂ : b₂ ⟶ b₃) :
    CastConj (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ ((σ ▷ v₁) ▷ v₂))))) ((u₁ ≫ u₂ ≫ u₃ ≫ u₄) ◁ (σ ▷ (v₁ ≫ v₂))) :=
  (castConj_comp_whiskerLeft u₁ _ _).trans
    (((castConj_comp_whiskerLeft u₂ _ _).trans
      (((castConj_comp_whiskerLeft u₃ u₄ _).trans
        ((castConj_whiskerRight_comp σ v₁ v₂).whiskerLeft u₄ |>.whiskerLeft u₃)).whiskerLeft u₂)).whiskerLeft u₁)

/-- G1 under a block `U₁`: the box conjugated by the braids with `U₂`, all under `U₁`, is the box under both blocks. -/
theorem box_under_two_blocks {U₁ U₂ C C' R : B} (h₀ : C ⟶ C') :
    (𝟙 U₁ ⊗ₘ (braid U₂ C ⊗ₘ 𝟙 R)) ≫ eqToHom (congrArg (U₁ ⊗ ·) (tensorObj_assoc C U₂ R)) ≫ (𝟙 U₁ ⊗ₘ (h₀ ⊗ₘ 𝟙 (U₂ ⊗ R))) ≫
        eqToHom (congrArg (U₁ ⊗ ·) (tensorObj_assoc C' U₂ R)).symm ≫ (𝟙 U₁ ⊗ₘ (braid C' U₂ ⊗ₘ 𝟙 R)) =
      eqToHom (congrArg (U₁ ⊗ ·) (tensorObj_assoc U₂ C R)) ≫ (𝟙 U₁ ⊗ₘ (𝟙 U₂ ⊗ₘ (h₀ ⊗ₘ 𝟙 R))) ≫
        eqToHom (congrArg (U₁ ⊗ ·) (tensorObj_assoc U₂ C' R)).symm := by
  have h := congrArg (fun k => 𝟙 U₁ ⊗ₘ k) (box_under_block (U := U₂) (R := R) h₀)
  simpa only [id_tensorHom_comp, id_tensorHom_eqToHom, Bicategory.Strict.assoc] using h

/-- G1 under a block, reassociated. -/
theorem box_under_two_blocks_assoc {U₁ U₂ C C' R T : B} (h₀ : C ⟶ C') (t : U₁ ⊗ ((U₂ ⊗ C') ⊗ R) ⟶ T) :
    (𝟙 U₁ ⊗ₘ (braid U₂ C ⊗ₘ 𝟙 R)) ≫ eqToHom (congrArg (U₁ ⊗ ·) (tensorObj_assoc C U₂ R)) ≫ (𝟙 U₁ ⊗ₘ (h₀ ⊗ₘ 𝟙 (U₂ ⊗ R))) ≫
        eqToHom (congrArg (U₁ ⊗ ·) (tensorObj_assoc C' U₂ R)).symm ≫ (𝟙 U₁ ⊗ₘ (braid C' U₂ ⊗ₘ 𝟙 R)) ≫ t =
      eqToHom (congrArg (U₁ ⊗ ·) (tensorObj_assoc U₂ C R)) ≫ (𝟙 U₁ ⊗ₘ (𝟙 U₂ ⊗ₘ (h₀ ⊗ₘ 𝟙 R))) ≫
        eqToHom (congrArg (U₁ ⊗ ·) (tensorObj_assoc U₂ C' R)).symm ≫ t := by
  have h := congrArg (· ≫ t) (box_under_two_blocks (U₁ := U₁) h₀)
  simpa only [Bicategory.Strict.assoc] using h

/-- `ts(υ₁ ++ (υ₂ ++ (in e ++ ρ'))) = ts υ₁ ⊗ (ts υ₂ ⊗ (ts(in e) ⊗ ts ρ'))`. -/
theorem windowIn_eq_block₂ (I : Interp r B) (e : Ev n) (υ₁ υ₂ ρ' : List (Strand m)) :
    tensorStrands I.obj (υ₁ ++ (υ₂ ++ (r.inputs e ++ ρ'))) =
      tensorStrands I.obj υ₁ ⊗ (tensorStrands I.obj υ₂ ⊗ (tensorStrands I.obj (r.inputs e) ⊗ tensorStrands I.obj ρ')) :=
  (tensorStrands_append I.obj _ _).trans (congrArg (tensorStrands I.obj υ₁ ⊗ ·) (windowIn_eq_block I e υ₂ ρ'))

theorem windowOut_eq_block₂ (I : Interp r B) (e : Ev n) (υ₁ υ₂ ρ' : List (Strand m)) :
    tensorStrands I.obj (υ₁ ++ (υ₂ ++ (r.outputs e ++ ρ'))) =
      tensorStrands I.obj υ₁ ⊗ (tensorStrands I.obj υ₂ ⊗ (tensorStrands I.obj (r.outputs e) ⊗ tensorStrands I.obj ρ')) :=
  (tensorStrands_append I.obj _ _).trans (congrArg (tensorStrands I.obj υ₁ ⊗ ·) (windowOut_eq_block I e υ₂ ρ'))

/-- **The event under two blocks is the box under both**: `deepBlock₂ I e υ₁ υ₂ ρ' = cast ≫ (𝟙 υ₁ ⊗ (𝟙 υ₂ ⊗ (cell e ⊗ 𝟙 ρ'))) ≫ cast`
(G1 twice). -/
theorem deepBlock₂_eq (I : Interp r B) (e : Ev n) (υ₁ υ₂ ρ' : List (Strand m)) :
    deepBlock₂ I e υ₁ υ₂ ρ' =
      eqToHom (windowIn_eq_block₂ I e υ₁ υ₂ ρ') ≫
        (𝟙 (tensorStrands I.obj υ₁) ⊗ₘ (𝟙 (tensorStrands I.obj υ₂) ⊗ₘ (I.cell e ⊗ₘ 𝟙 (tensorStrands I.obj ρ')))) ≫
        eqToHom (windowOut_eq_block₂ I e υ₁ υ₂ ρ').symm := by
  unfold deepBlock₂ placed
  rw [blockLetter_nil, blockLetter_nil, tensorHom_id_congr (I.cell e) (tensorStrands_append I.obj υ₁ (υ₂ ++ ρ'))]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rw [box_under_block_assoc]
  unfold blockLetter
  rw [tensorHom_id_congr (I.cell e) (tensorStrands_append I.obj υ₂ ρ'), id_tensorHom_comp, id_tensorHom_comp, id_tensorHom_eqToHom,
    id_tensorHom_eqToHom]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rw [box_under_two_blocks_assoc]
  simp only [eqToHom_trans, eqToHom_trans_assoc]

end HexTools

end Cattrace.MonoidalBicategory.NecklaceSigma
