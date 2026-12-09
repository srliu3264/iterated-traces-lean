import Cattrace.Bicategory.Monoidal.NecklaceSigma.SwapWindowIndependence.Bricks
import Cattrace.Bicategory.Monoidal.NecklaceSigma.StarPartner
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# B4 (`sigma_swap_layout_independent`), steps D2 and D4 — FROZEN STUBS for the text protocol (G2 hand cb, 2026-11-17 19:1xZ)

Node `lem_sigma_swap_layout_independence` (B4 = `sigma_swap_layout_independent`, `Cattrace.Bicategory.Monoidal.NecklaceSigma.SwapWindowIndependence`).
Carrier: s2core's repaired `Cattrace.Bicategory.Monoidal.NecklaceSigma.Formal` (lean/.sandbox/G2/carrier_set; braid cells are WORDS of adjacent
letters: `swapAdj`, `letterCell`, `applyWord`, `arrWordCell`, `IsBraidWord`; windows carry `prefix_spelled`/`suffix_spelled : IsSpelledBy`).
The PART module of the head `SwapWindowIndependence` carrying steps D2 (G4 hand F1's proofs) and D4 (G4 hand F2's proofs and private `_g4`
helpers), 2026-11-17; S2a/S2b are in the sibling part `Bricks`. Statements as in the frozen stub file lean/.sandbox/G2/swapwindow_cb/stubs/SwapWindowSteps.lean (6db7b664).
Quasistrict setting: `attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid` — 1-cell composition is strictly
associative here (`Bicategory.Strict.assoc`), the associator and unitors are casts (`IsCastIso.associator`).

* **D2** (cast partners): `isCast_blockInterchange_letterCell_snd`, `isCast_blockInterchange_arrWordCell_snd`, `isCast_blockInterchange_of_isBraidWord`.
* **D4** (the two windows differ by a rest word): `applyWord_map_add`, `arrWordCell_append_left`, `IsSpelledBy.tgt_perm`, `IsSpelledBy.tgt_nodup`,
  `SwapWindow.rest_perm`, `SwapWindow.prefix_eq`, `SwapWindow.suffix_eq`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

open Cattrace.BraidedMonoidalBicategory

namespace NecklaceSigma

open Cattrace.Combinatorics Cattrace.NecklaceSigma
open scoped Cattrace.MonoidalBicategory

variable {n m : ℕ} {r : Routing n m}

/-! ### D2: braid words are cast partners of every event (QS.3 letter by letter) -/

/-- **D2a (stub).** A braid letter is a cast partner of every event `g : X ⟶ X'`: `IsCastIso (blockInterchange g (letterCell obj k σ))`.
PROOF: induction on `k` and `σ` following the clauses of `letterCell`. Clause `0, a :: b :: τ`: the letter is
`assocInv (obj a) (obj b) (tS τ) ≫ (braid (obj a) (obj b) ⊗ₘ 𝟙 (tS τ)) ≫ assoc (obj b) (obj a) (tS τ)`; its three factors are cast partners —
`isCast_blockInterchange_assocInv_snd g _ _ _`, `isCast_blockInterchange_tensorHom_id_snd_of _ (isCast_blockInterchange_braid_snd g)` (S2b above
with the landed QS.3 row for a braiding partner), `isCast_blockInterchange_assoc_snd g _ _ _` (all `Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic`
/ `Quasistrict`); the composite by the cocycle `isCast_blockInterchange_comp_snd g` (`NecklaceSigma.StarPartner`) twice. Clauses `0, []`, `0, [_]`
and `_ + 1, []`: the letter is `𝟙 _`, `isCast_blockInterchange_id_snd`. Clause `k + 1, a :: τ`: the letter is `𝟙 (obj a) ⊗ₘ letterCell obj k τ`;
by the induction hypothesis at the event `g ⊗ₘ 𝟙 (obj a)` (the hypothesis must be stated for ALL events `g`, so induct on `k, σ` generalizing
`X X' g`), `isCast_blockInterchange_id_tensorHom_snd_of (obj a)` (S2a above) gives the claim. -/
theorem isCast_blockInterchange_letterCell_snd {X X' : B} (g : X ⟶ X') (obj : Strand m → B) (k : ℕ) (σ : List (Strand m)) :
    IsCastIso (blockInterchange g (letterCell obj k σ)) := by
  induction k generalizing X X' g σ with
  | zero =>
    match σ with
    | [] => exact isCast_blockInterchange_id_snd g _
    | [_] => exact isCast_blockInterchange_id_snd g _
    | a :: b :: τ =>
      exact isCast_blockInterchange_comp_snd g (isCast_blockInterchange_assocInv_snd g _ _ _)
        (isCast_blockInterchange_comp_snd g
          (isCast_blockInterchange_tensorHom_id_snd_of _ (isCast_blockInterchange_braid_snd g))
          (isCast_blockInterchange_assoc_snd g _ _ _))
  | succ k ih =>
    match σ with
    | [] => exact isCast_blockInterchange_id_snd g _
    | a :: τ => exact isCast_blockInterchange_id_tensorHom_snd_of (obj a) (ih (g ⊗ₘ 𝟙 (obj a)) τ)

/-- **D2b (stub).** A word of letters is a cast partner: `IsCastIso (blockInterchange g (arrWordCell obj σ w))`. PROOF: induction on `w`
generalizing `σ`: `[]` is `𝟙 _` (`isCast_blockInterchange_id_snd`); `k :: w` is `letterCell obj k σ ≫ arrWordCell obj (swapAdj k σ) w`, a cast
partner by `isCast_blockInterchange_comp_snd g (isCast_blockInterchange_letterCell_snd g obj k σ) (ih _)`. -/
theorem isCast_blockInterchange_arrWordCell_snd {X X' : B} (g : X ⟶ X') (obj : Strand m → B) (σ : List (Strand m)) (w : List ℕ) :
    IsCastIso (blockInterchange g (arrWordCell obj σ w)) := by
  induction w generalizing σ with
  | nil => exact isCast_blockInterchange_id_snd g _
  | cons k w ih =>
    exact isCast_blockInterchange_comp_snd g (isCast_blockInterchange_letterCell_snd g obj k σ) (ih _)

/-- **D2c (stub).** A braid word is a cast partner. PROOF: `obtain ⟨w, h, rfl⟩ := hf`; the cell is `arrWordCell obj σ w ≫ eqToHom _`;
`isCast_blockInterchange_comp_snd g (isCast_blockInterchange_arrWordCell_snd g obj σ w) (isCast_blockInterchange_eqToHom_snd g _)`. -/
theorem isCast_blockInterchange_of_isBraidWord {X X' : B} (g : X ⟶ X') {obj : Strand m → B} {σ τ : List (Strand m)}
    {f : tensorStrands obj σ ⟶ tensorStrands obj τ} (hf : IsBraidWord obj f) : IsCastIso (blockInterchange g f) := by
  obtain ⟨w, h, rfl⟩ := hf
  exact isCast_blockInterchange_comp_snd g (isCast_blockInterchange_arrWordCell_snd g obj σ w)
    (isCast_blockInterchange_eqToHom_snd g _)

/-! ### D4: the two windows of one Σ-move differ by a braid word on the rest -/

/-- (F2, D4 helper) `swapAdj` under a prefix `α`: the letter shifted by `|α|` acts on the tail. -/
private theorem swapAdj_append_left_g4 {γ : Type} (α : List γ) (k : ℕ) (ρ : List γ) :
    swapAdj (k + α.length) (α ++ ρ) = α ++ swapAdj k ρ := by
  induction α with
  | nil => rfl
  | cons a α ih =>
    show a :: swapAdj (k + α.length) (α ++ ρ) = a :: (α ++ swapAdj k ρ)
    rw [ih]

/-- **D4a₀ (stub, combinatorial).** A word shifted by `|α|` acts under `α`: `applyWord (α ++ ρ) (w.map (· + α.length)) = α ++ applyWord ρ w`.
PROOF: induction on `w` generalizing `ρ`; the step is `swapAdj (k + α.length) (α ++ ρ) = α ++ swapAdj k ρ`, by induction on `α` from the
clauses `swapAdj (k+1) (a :: τ) = a :: swapAdj k τ`. -/
theorem applyWord_map_add {γ : Type} (α ρ : List γ) (w : List ℕ) :
    applyWord (α ++ ρ) (w.map (· + α.length)) = α ++ applyWord ρ w := by
  induction w generalizing ρ with
  | nil => rfl
  | cons k w ih =>
    show applyWord (swapAdj (k + α.length) (α ++ ρ)) (w.map (· + α.length)) = α ++ applyWord (swapAdj k ρ) w
    rw [swapAdj_append_left_g4]
    exact ih _

/-- (F2, D4 helper) Nested identity whiskering is whiskering by the tensor, through the strict associativity casts
(`tensorHom_assoc`, `id_tensorHom_id`). -/
private theorem id_tensorHom_id_tensorHom_g4 (X Y : B) {Z Z' : B} (h : Z ⟶ Z') :
    𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ h) = eqToHom (tensorObj_assoc X Y Z).symm ≫ (𝟙 (X ⊗ Y) ⊗ₘ h) ≫ eqToHom (tensorObj_assoc X Y Z') := by
  rw [← id_tensorHom_id, tensorHom_assoc]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- (F2, D4 helper) A letter shifted by `|α|` is the letter on the tail whiskered under `tensorStrands obj α`, through the
`tensorStrands_append` casts: induction on `α` from the clause `letterCell obj (k + 1) (a :: τ) = 𝟙 (obj a) ⊗ₘ letterCell obj k τ`
(`id_tensorHom` for `α = []`, `id_tensorHom_comp`/`id_tensorHom_eqToHom`/`id_tensorHom_id_tensorHom_g4` for the step). -/
private theorem letterCell_append_left_g4 (obj : Strand m → B) (α : List (Strand m)) (k : ℕ) (ρ : List (Strand m)) :
    letterCell obj (k + α.length) (α ++ ρ) =
      eqToHom (tensorStrands_append obj α ρ) ≫ (𝟙 (tensorStrands obj α) ⊗ₘ letterCell obj k ρ) ≫
        eqToHom ((tensorStrands_append obj α (swapAdj k ρ)).symm.trans
          (congrArg (tensorStrands obj) (swapAdj_append_left_g4 α k ρ).symm)) := by
  induction α with
  | nil =>
    show letterCell obj k ρ = eqToHom (unit_tensorObj (tensorStrands obj ρ)).symm ≫ (𝟙 (unitObj B) ⊗ₘ letterCell obj k ρ) ≫
      eqToHom (unit_tensorObj (tensorStrands obj (swapAdj k ρ)))
    rw [id_tensorHom]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
  | cons a α ih =>
    show 𝟙 (obj a) ⊗ₘ letterCell obj (k + α.length) (α ++ ρ) =
      eqToHom _ ≫ (𝟙 (obj a ⊗ tensorStrands obj α) ⊗ₘ letterCell obj k ρ) ≫ eqToHom _
    rw [ih]
    simp only [id_tensorHom_comp, id_tensorHom_eqToHom, id_tensorHom_id_tensorHom_g4, Category.assoc, eqToHom_trans,
      eqToHom_trans_assoc]

/-- (F2, D4 helper) `arrWordCell` transported along an equality of arrangements. -/
private theorem arrWordCell_congr_g4 (obj : Strand m → B) {σ σ' : List (Strand m)} (h : σ = σ') (w : List ℕ) :
    arrWordCell obj σ w = eqToHom (congrArg (tensorStrands obj) h) ≫ arrWordCell obj σ' w ≫
      eqToHom (show tensorStrands obj (applyWord σ' w) = tensorStrands obj (applyWord σ w) by rw [h]) := by
  subst h
  simp only [eqToHom_refl, Bicategory.Strict.id_comp, Bicategory.Strict.comp_id]

/-- **D4a (stub).** A word on the rest `ρ`, shifted under the arrangement `α`, is the word on `α ++ ρ` read under `𝟙 (tS α) ⊗ −`, through the
`tensorStrands_append` casts. PROOF: induction on `w` generalizing `ρ`. `[]`: both sides are casts between equal 1-cells (`id_tensorHom_id`,
`eqToHom_trans`, `eqToHom_refl`). `k :: w`: `arrWordCell obj (α ++ ρ) ((k + |α|) :: …) = letterCell obj (k + |α|) (α ++ ρ) ≫ arrWordCell … w`; the
letter under `α` is `eqToHom ≫ (𝟙 (tS α) ⊗ₘ letterCell obj k ρ) ≫ eqToHom` — the lemma `letterCell_append_left` to be proved first by induction on
`α` from the clause `letterCell obj (k+1) (a :: τ) = 𝟙 (obj a) ⊗ₘ letterCell obj k τ` and `tensorStrands_append`, `tensorObj_assoc` (strictness)
and `id_tensorHom_comp`/`id_tensorHom_eqToHom` (`Cattrace.Bicategory.Monoidal.Gray`) — then the induction hypothesis on the arrangement
`swapAdj k ρ` (`applyWord_map_add`'s step for the index) and `id_tensorHom_comp` fuse the two factors; `eqToHom_trans`. -/
theorem arrWordCell_append_left (obj : Strand m → B) (α ρ : List (Strand m)) (w : List ℕ) :
    arrWordCell obj (α ++ ρ) (w.map (· + α.length)) =
      eqToHom (tensorStrands_append obj α ρ) ≫ (𝟙 (tensorStrands obj α) ⊗ₘ arrWordCell obj ρ w) ≫
        eqToHom ((tensorStrands_append obj α (applyWord ρ w)).symm.trans (congrArg (tensorStrands obj) (applyWord_map_add α ρ w).symm)) := by
  induction w generalizing ρ with
  | nil =>
    show 𝟙 (tensorStrands obj (α ++ ρ)) = eqToHom (tensorStrands_append obj α ρ) ≫
      (𝟙 (tensorStrands obj α) ⊗ₘ 𝟙 (tensorStrands obj ρ)) ≫ eqToHom (tensorStrands_append obj α ρ).symm
    rw [id_tensorHom_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
  | cons k w ih =>
    show letterCell obj (k + α.length) (α ++ ρ) ≫ arrWordCell obj (swapAdj (k + α.length) (α ++ ρ)) (w.map (· + α.length)) =
      eqToHom (tensorStrands_append obj α ρ) ≫
        (𝟙 (tensorStrands obj α) ⊗ₘ (letterCell obj k ρ ≫ arrWordCell obj (swapAdj k ρ) w)) ≫
        eqToHom (_ : tensorStrands obj α ⊗ tensorStrands obj (applyWord (swapAdj k ρ) w) =
          tensorStrands obj (applyWord (swapAdj (k + α.length) (α ++ ρ)) (w.map (· + α.length))))
    rw [arrWordCell_congr_g4 obj (swapAdj_append_left_g4 α k ρ), ih (swapAdj k ρ), letterCell_append_left_g4]
    simp only [id_tensorHom_comp, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- (F2, D4 helper) Two well-formed chains of one event list from permuted starts end on permuted arrangements: at each event the two
`pre` cells are braid words onto `inputs ++ rest`, `inputs ++ rest'` (`IsBraidWord.perm`), so the rests are permuted
(`List.perm_append_left_iff`), then the `post` cells carry the permutation to the next stackings; the final cells are braid words. -/
private theorem chain_wf_tgt_perm_g4 {I : Interp r B} {es : List (Ev n)} {σ σ' τ τ' : List (Strand m)} {c : Chain I es σ τ}
    {c' : Chain I es σ' τ'} (hc : c.WF) (hc' : c'.WF) (h : σ.Perm σ') : τ.Perm τ' := by
  induction hc generalizing σ' τ' with
  | nil β hβ =>
    cases hc' with
    | nil β' hβ' => exact (hβ.perm.trans h).trans hβ'.perm.symm
  | cons e rest pre post c hpre hpost hc ih =>
    cases hc' with
    | cons _ rest' pre' post' c' hpre' hpost' hc' =>
      have h1 : (r.inputs e ++ rest).Perm (r.inputs e ++ rest') := hpre.perm.trans (h.trans hpre'.perm.symm)
      have h2 : rest.Perm rest' := (List.perm_append_left_iff _).mp h1
      exact ih hc' (hpost.perm.trans ((h2.append_left (r.outputs e)).trans hpost'.perm.symm))

/-- **D4b (stub).** Two spelled 1-cells of one event list from one arrangement end on permuted arrangements. PROOF: `obtain ⟨c, hc, -, -⟩ := hf`,
`obtain ⟨c', hc', -, -⟩ := hg`; induction on `es` with `c, c'` (`cases`): `.nil β` / `.nil β'`: `IsBraidWord.perm` of the two final cells (from
`Chain.WF.nil`) gives `τ.Perm σ`, `τ'.Perm σ`, hence `τ.Perm τ'`. `.cons e rest pre post c` / `.cons e rest' pre' post' c'`: the `pre`s are braid
words (`WF.cons`), so `(inputs e ++ rest).Perm σ` and `(inputs e ++ rest').Perm σ`, hence `rest.Perm rest'` (`List.perm_append_left_iff`);
then `(outputs e ++ rest).Perm (outputs e ++ rest')` (`List.Perm.append_left`), the `post`s are braid words, so the next stackings `σ'`, `σ''`
are Perm-related; the induction hypothesis needs equal starts — generalize: prove the statement for chains from PERMUTED starts
(`σ.Perm σ'`), which is what the step provides. -/
theorem IsSpelledBy.tgt_perm {I : Interp r B} {es : List (Ev n)} {σ τ τ' : List (Strand m)}
    {f : tensorStrands I.obj σ ⟶ tensorStrands I.obj τ} {g : tensorStrands I.obj σ ⟶ tensorStrands I.obj τ'}
    (hf : IsSpelledBy I es f) (hg : IsSpelledBy I es g) : τ.Perm τ' := by
  obtain ⟨c, hc, -, -⟩ := hf
  obtain ⟨c', hc', -, -⟩ := hg
  exact chain_wf_tgt_perm_g4 hc hc' (List.Perm.refl σ)

/-- **D4c (stub).** A spelled 1-cell ends on a nodup arrangement. PROOF: `obtain ⟨c, -, hn, -⟩ := hf`; induction on `c`: `Chain.Nodup.nil` carries
`hτ : τ.Nodup`; `Chain.Nodup.cons` recurses into the tail. -/
theorem IsSpelledBy.tgt_nodup {I : Interp r B} {es : List (Ev n)} {σ τ : List (Strand m)}
    {f : tensorStrands I.obj σ ⟶ tensorStrands I.obj τ} (hf : IsSpelledBy I es f) : τ.Nodup := by
  obtain ⟨c, -, hn, -⟩ := hf; exact hn.tgt_nodup

/-- **D4d (stub).** The rests of two windows of one move are permutations of each other. PROOF: `IsSpelledBy.tgt_perm W.prefix_spelled
W'.prefix_spelled : (windowIn e₁ e₂ W.ρ).Perm (windowIn e₁ e₂ W'.ρ)`, i.e. `(inputs e₁ ++ (inputs e₂ ++ W.ρ)).Perm (inputs e₁ ++ (inputs e₂ ++ W'.ρ))`;
cancel the common prefix twice (`List.perm_append_left_iff`). -/
theorem SwapWindow.rest_perm {I : Interp r B} {ℓ : Order n} {sp : Spelling I ℓ} {i : Pos n} {sp' : Spelling I (swapPos ℓ i)}
    (W W' : SwapWindow sp i sp') : W.ρ.Perm W'.ρ := by
  have h := IsSpelledBy.tgt_perm W.prefix_spelled W'.prefix_spelled
  exact (List.perm_append_left_iff _).mp ((List.perm_append_left_iff _).mp h)

/-- (F2, D4 helper) A braid word on `ρ` read under the strands `α` through the `tensorStrands_append` casts is a braid word on `α ++ ρ`
(the word shifted by `|α|`: `arrWordCell_append_left`, `applyWord_map_add`). -/
private theorem isBraidWord_under_g4 (obj : Strand m → B) (α : List (Strand m)) {ρ τ : List (Strand m)}
    {f : tensorStrands obj ρ ⟶ tensorStrands obj τ} (hf : IsBraidWord obj f) :
    IsBraidWord obj (eqToHom (tensorStrands_append obj α ρ) ≫ (𝟙 (tensorStrands obj α) ⊗ₘ f) ≫
      eqToHom (tensorStrands_append obj α τ).symm) := by
  obtain ⟨w, hw, rfl⟩ := hf
  refine ⟨w.map (· + α.length), (applyWord_map_add α ρ w).trans (congrArg (α ++ ·) hw), ?_⟩
  rw [arrWordCell_append_left]
  simp only [Category.assoc, id_tensorHom_comp, id_tensorHom_eqToHom, eqToHom_trans]

/-- **D4e (stub, the prefixes).** The second window's prefix is the first's followed by a rest word read under `inputs e₁ ++ inputs e₂`.
PROOF: `obtain ⟨w, hw⟩ := exists_word_of_perm (W.rest_perm W') hρ'` with `hρ' : W'.ρ.Nodup` from `IsSpelledBy.tgt_nodup W'.prefix_spelled`
(`List.Nodup.of_append_right` twice on `windowIn`). The rest word `γ := eqToHom ≫ (𝟙 ⊗ₘ (eqToHom ≫ (𝟙 ⊗ₘ (arrWordCell I.obj W.ρ w ≫ eqToHom _)) ≫ eqToHom)) ≫ eqToHom`
is a braid word on `windowIn e₁ e₂ W.ρ` (`IsBraidWord`): by `arrWordCell_append_left` twice (at `inputs e₂` then `inputs e₁`) it is
`arrWordCell I.obj (windowIn …) (w.map (· + |inputs e₂|)).map (· + |inputs e₁|)) ≫ eqToHom _`, so `⟨that word, by applyWord_map_add, …⟩`.
Then `W.prefix_ ≫ γ` is spelled by the same events (`IsSpelledBy.comp_word W.prefix_spelled hγ hnodup`, `hnodup : (windowIn e₁ e₂ W'.ρ).Nodup`
from `IsSpelledBy.tgt_nodup W'.prefix_spelled`), and `IsSpelledBy.eq W'.prefix_spelled (…)` (D6 through `Chain.eval_eq`) gives the equality. -/
theorem SwapWindow.prefix_eq {I : Interp r B} {ℓ : Order n} {sp : Spelling I ℓ} {i : Pos n} {sp' : Spelling I (swapPos ℓ i)}
    (W W' : SwapWindow sp i sp') :
    ∃ (w : List ℕ) (h : applyWord W.ρ w = W'.ρ),
      W'.prefix_ = W.prefix_ ≫ eqToHom (tensorStrands_append I.obj _ _) ≫
        (𝟙 (tensorStrands I.obj (r.inputs (ℓ i.castSucc))) ⊗ₘ
          (eqToHom (tensorStrands_append I.obj _ _) ≫ (𝟙 (tensorStrands I.obj (r.inputs (ℓ i.succ))) ⊗ₘ
            (arrWordCell I.obj W.ρ w ≫ eqToHom (congrArg (tensorStrands I.obj) h))) ≫ eqToHom (tensorStrands_append I.obj _ _).symm)) ≫
        eqToHom (tensorStrands_append I.obj _ _).symm := by
  have hρ' : W'.ρ.Nodup := (W'.prefix_spelled.tgt_nodup.of_append_right).of_append_right
  obtain ⟨w, h⟩ := exists_word_of_perm (W.rest_perm W') hρ'
  refine ⟨w, h, ?_⟩
  exact IsSpelledBy.eq W'.prefix_spelled (W.prefix_spelled.comp_word
    (isBraidWord_under_g4 I.obj _ (isBraidWord_under_g4 I.obj _ ⟨w, h, rfl⟩)) W'.prefix_spelled.tgt_nodup)

/-- **D4f (stub, the suffixes).** The first window's suffix is a rest word (under `outputs e₁ ++ outputs e₂`) followed by the second's.
PROOF: as D4e with the same word `w` (`exists_word_of_perm (W.rest_perm W') hρ'`): the rest word `γ'` on `windowOut e₁ e₂ W.ρ` is a braid word
(`arrWordCell_append_left` twice), `γ' ≫ W'.suffix_` is spelled by the events after the pair (`IsSpelledBy.word_comp hγ' hnodup W'.suffix_spelled`,
`hnodup : (windowOut e₁ e₂ W.ρ).Nodup` — the SOURCE of `W.suffix_`: from `W.eval_first`? no: from `sp.nodup`'s stackings is not direct; use
`IsSpelledBy.tgt_nodup W.prefix_spelled` for `windowIn W.ρ` and transport the Nodup to `windowOut W.ρ` by `windowIn`/`windowOut` sharing `W.ρ`
with the events' outputs nodup — if this is not available, take the Nodup of `windowOut e₁ e₂ W.ρ` as an extra hypothesis and report it), and
`IsSpelledBy.eq W.suffix_spelled (…)` gives the equality. -/
theorem SwapWindow.suffix_eq {I : Interp r B} {ℓ : Order n} {sp : Spelling I ℓ} {i : Pos n} {sp' : Spelling I (swapPos ℓ i)}
    (W W' : SwapWindow sp i sp') :
    ∃ (w : List ℕ) (h : applyWord W.ρ w = W'.ρ),
      W.suffix_ = (eqToHom (tensorStrands_append I.obj _ _) ≫
        (𝟙 (tensorStrands I.obj (r.outputs (ℓ i.castSucc))) ⊗ₘ
          (eqToHom (tensorStrands_append I.obj _ _) ≫ (𝟙 (tensorStrands I.obj (r.outputs (ℓ i.succ))) ⊗ₘ
            (arrWordCell I.obj W.ρ w ≫ eqToHom (congrArg (tensorStrands I.obj) h))) ≫ eqToHom (tensorStrands_append I.obj _ _).symm)) ≫
        eqToHom (tensorStrands_append I.obj _ _).symm) ≫ W'.suffix_ := by
  have hρ' : W'.ρ.Nodup := (W'.prefix_spelled.tgt_nodup.of_append_right).of_append_right
  obtain ⟨w, h⟩ := exists_word_of_perm (W.rest_perm W') hρ'
  refine ⟨w, h, ?_⟩
  exact IsSpelledBy.eq W.suffix_spelled (IsSpelledBy.word_comp
    (isBraidWord_under_g4 I.obj _ (isBraidWord_under_g4 I.obj _ ⟨w, h, rfl⟩)) W.suffix_spelled.src_nodup
    W'.suffix_spelled)

end NecklaceSigma

end Cattrace.MonoidalBicategory
