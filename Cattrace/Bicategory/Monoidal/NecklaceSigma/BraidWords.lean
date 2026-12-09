import Cattrace.Combinatorics.NecklaceGallery
import Cattrace.Bicategory.Monoidal.NecklaceWord

/-!
# Braid words on arrangements: the 0-cells of stackings, the adjacent letters and their words (interface module of the
Σ-gallery carrier; split from `NecklaceSigma/Formal.lean` 2026-11-17, texts verbatim)

The letters are adjacent crossings of strands, so that a word's permutation is read off the arrangements (on nodup arrangements two
words between the same arrangements have the same permutation — the fact D6 of `NecklaceSigma/LetterRelations.lean`, which imports
this module). `Formal.lean` (interpretations, chains, spellings, windows) imports this module; the consumers of D6 import
`LetterRelations`. Nothing here depends on a routing.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
  Cattrace.BraidedMonoidalBicategory
open scoped Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {n m : ℕ}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The 0-cell of a stacking of strands (bottom to top, right-bracketed, inner unit). -/
def tensorStrands (obj : Strand m → B) (σ : List (Strand m)) : B := nestObj (σ.map obj) (unitObj B)

/-- **The 0-cell of a concatenated stacking is the tensor of the two** (quasistrict: strict associativity `tensorObj_assoc` and the
unit `unit_tensorObj`), the cast every event placement uses. -/
theorem tensorStrands_append (obj : Strand m → B) (σ τ : List (Strand m)) :
    tensorStrands obj (σ ++ τ) = tensorStrands obj σ ⊗ tensorStrands obj τ := by
  induction σ with
  | nil => exact (unit_tensorObj _).symm
  | cons x xs ih =>
    show obj x ⊗ tensorStrands obj (xs ++ τ) = (obj x ⊗ tensorStrands obj xs) ⊗ tensorStrands obj τ
    rw [ih]; exact (tensorObj_assoc _ _ _).symm

/-! ### Braid words on arrangements: the letters are adjacent crossings of strands, so that a word's permutation is read off the
arrangements (on nodup arrangements two words between the same arrangements have the same permutation) -/

/-- `swapAdj k σ`: the arrangement with the strands at positions `k`, `k+1` exchanged (`σ` itself when `k+1` is out of range). -/
def swapAdj {α : Type} : ℕ → List α → List α
  | 0, a :: b :: τ => b :: a :: τ
  | 0, σ => σ
  | k + 1, a :: τ => a :: swapAdj k τ
  | _ + 1, [] => []

/-- The braid letter at position `k`: the crossing `assocInv ≫ (braid ⊗ 𝟙) ≫ assoc` of the strands at `k`, `k+1` under the strands
below them (the identity when `k+1` is out of range). -/
def letterCell (obj : Strand m → B) : (k : ℕ) → (σ : List (Strand m)) → (tensorStrands obj σ ⟶ tensorStrands obj (swapAdj k σ))
  | 0, a :: b :: τ => assocInv (obj a) (obj b) (tensorStrands obj τ) ≫ (braid (obj a) (obj b) ⊗ₘ 𝟙 (tensorStrands obj τ)) ≫
      assoc (obj b) (obj a) (tensorStrands obj τ)
  | 0, [] => 𝟙 _
  | 0, [_] => 𝟙 _
  | k + 1, a :: τ => 𝟙 (obj a) ⊗ₘ letterCell obj k τ
  | _ + 1, [] => 𝟙 _

/-- The arrangement after a word of letters, first letter first. -/
def applyWord {α : Type} (σ : List α) : List ℕ → List α
  | [] => σ
  | k :: w => applyWord (swapAdj k σ) w

/-- The braid 1-cell of a word on an arrangement. -/
def arrWordCell (obj : Strand m → B) (σ : List (Strand m)) : (w : List ℕ) → (tensorStrands obj σ ⟶ tensorStrands obj (applyWord σ w))
  | [] => 𝟙 _
  | k :: w => letterCell obj k σ ≫ arrWordCell obj (swapAdj k σ) w

theorem applyWord_append {α : Type} (σ : List α) (w w' : List ℕ) : applyWord σ (w ++ w') = applyWord (applyWord σ w) w' := by
  induction w generalizing σ with
  | nil => rfl
  | cons k w ih => exact ih (swapAdj k σ)

/-- A letter exchanges two entries: the arrangement is a permutation of the one before. -/
theorem swapAdj_perm {α : Type} (σ : List α) (k : ℕ) : (swapAdj k σ).Perm σ := by
  induction σ generalizing k with
  | nil => cases k <;> exact List.Perm.refl _
  | cons a τ ih =>
    cases k with
    | zero =>
      cases τ with
      | nil => exact List.Perm.refl _
      | cons b τ => exact List.Perm.swap a b τ
    | succ k => exact List.Perm.cons a (ih k)

theorem applyWord_perm {α : Type} (σ : List α) (w : List ℕ) : (applyWord σ w).Perm σ := by
  induction w generalizing σ with
  | nil => exact List.Perm.refl _
  | cons k w ih => exact (ih (swapAdj k σ)).trans (swapAdj_perm σ k)

/-- **A braid word between two arrangements**: the 1-cell of a word of adjacent letters taking `σ` to `τ`, through the cast. -/
def IsBraidWord (obj : Strand m → B) {σ τ : List (Strand m)} (f : tensorStrands obj σ ⟶ tensorStrands obj τ) : Prop :=
  ∃ (w : List ℕ) (h : applyWord σ w = τ), f = arrWordCell obj σ w ≫ eqToHom (congrArg (tensorStrands obj) h)

theorem IsBraidWord.id (obj : Strand m → B) (σ : List (Strand m)) : IsBraidWord obj (𝟙 (tensorStrands obj σ)) :=
  ⟨[], rfl, by show 𝟙 _ = 𝟙 _ ≫ eqToHom _; rw [Bicategory.Strict.id_comp]; rfl⟩

theorem IsBraidWord.cast (obj : Strand m → B) {σ τ : List (Strand m)} (h : σ = τ) :
    IsBraidWord obj (CategoryTheory.eqToHom (congrArg (tensorStrands obj) h)) :=
  ⟨[], h, by show CategoryTheory.eqToHom _ = 𝟙 _ ≫ CategoryTheory.eqToHom _; rw [Bicategory.Strict.id_comp]⟩

theorem IsBraidWord.perm {obj : Strand m → B} {σ τ : List (Strand m)} {f : tensorStrands obj σ ⟶ tensorStrands obj τ}
    (hf : IsBraidWord obj f) : τ.Perm σ := by
  obtain ⟨w, rfl, -⟩ := hf
  exact applyWord_perm σ w

/-- **Words concatenate** (fact): the cell of `w ++ w'` is the cell of `w` then the cell of `w'` on the arrangement `w` reaches. -/
theorem arrWordCell_append (obj : Strand m → B) (σ : List (Strand m)) (w w' : List ℕ) :
    arrWordCell obj σ (w ++ w') ≫ eqToHom (congrArg (tensorStrands obj) (applyWord_append σ w w')) =
      arrWordCell obj σ w ≫ arrWordCell obj (applyWord σ w) w' := by
  induction w generalizing σ with
  | nil =>
    show arrWordCell obj σ w' ≫ 𝟙 _ = 𝟙 _ ≫ arrWordCell obj σ w'
    rw [Bicategory.Strict.comp_id, Bicategory.Strict.id_comp]
  | cons k w ih =>
    show (letterCell obj k σ ≫ arrWordCell obj (swapAdj k σ) (w ++ w')) ≫
        eqToHom (congrArg (tensorStrands obj) (applyWord_append (swapAdj k σ) w w')) =
      (letterCell obj k σ ≫ arrWordCell obj (swapAdj k σ) w) ≫ arrWordCell obj (applyWord (swapAdj k σ) w) w'
    rw [Bicategory.Strict.assoc, Bicategory.Strict.assoc, ih]

/-- **Braid words compose** (fact; from `arrWordCell_append`). -/
theorem IsBraidWord.comp {obj : Strand m → B} {σ τ υ : List (Strand m)} {f : tensorStrands obj σ ⟶ tensorStrands obj τ}
    {g : tensorStrands obj τ ⟶ tensorStrands obj υ} (hf : IsBraidWord obj f) (hg : IsBraidWord obj g) : IsBraidWord obj (f ≫ g) := by
  obtain ⟨w, rfl, rfl⟩ := hf
  obtain ⟨w', rfl, rfl⟩ := hg
  refine ⟨w ++ w', applyWord_append σ w w', ?_⟩
  rw [arrWordCell_append, eqToHom_refl, eqToHom_refl, Bicategory.Strict.comp_id, Bicategory.Strict.comp_id]

/-- A word with every letter raised by one acts under the bottom strand (G1 hand CR, 2026-11-17; public since the eval_eq re-land:
the shifted word `IsBraidWord.whiskerLeft_append` of `LetterRelations` rests on it). -/
theorem applyWord_cons_map_succ {α : Type} (x : α) : ∀ (σ : List α) (w : List ℕ),
    applyWord (x :: σ) (w.map (· + 1)) = x :: applyWord σ w
  | _, [] => rfl
  | σ, k :: w => applyWord_cons_map_succ x (swapAdj k σ) w

/-- **A braid word exists for every permutation**: by induction on the permutation (cons: the word shifted by one; swap: `[0]`;
trans: `++`) — the nodup hypothesis is not needed (G1 hand CR, 2026-11-17); `permWord` below realises the word constructively. -/
theorem exists_word_of_perm {σ τ : List (Strand m)} (h : σ.Perm τ) (_hτ : τ.Nodup) : ∃ w : List ℕ, applyWord σ w = τ := by
  clear _hτ
  induction h with
  | nil => exact ⟨[], rfl⟩
  | cons x _ ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨w.map (· + 1), by rw [applyWord_cons_map_succ, hw]⟩
  | swap x y l => exact ⟨[0], rfl⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨w₁, hw₁⟩ := ih₁
    obtain ⟨w₂, hw₂⟩ := ih₂
    exact ⟨w₁ ++ w₂, by rw [applyWord_append, hw₁, hw₂]⟩

/-! #### Private helpers of `IsBraidWord.blockBraid` (G1 hand BB, 2026-11-17): the block braid is split into adjacent letters by the
strict hexagons, strand by strand — `hexS` peels the bottom strand of `σ₁`, `hexR` the bottom strand of `σ₂` — as `HEq`s of 1-cells over
propositionally equal 0-cells (the toolkit of `ThreeFoldBraidCompat.Canonical`), then cast into the frozen statement. -/

private theorem tensorStrands_cons_BB (obj : Strand m → B) (a : Strand m) (σ : List (Strand m)) :
    tensorStrands obj (a :: σ) = obj a ⊗ tensorStrands obj σ := rfl

private theorem tensorStrands_nil_BB (obj : Strand m → B) : tensorStrands obj [] = unitObj B := rfl

private theorem applyWord_singleton_BB {α : Type} (σ : List α) (k : ℕ) : applyWord σ [k] = swapAdj k σ := rfl

/-- The letter at the depth of a prefix exchanges the two strands right after it. -/
private theorem swapAdj_append_BB {α : Type} (ρ₀ : List α) (z w : α) (rest : List α) :
    swapAdj ρ₀.length (ρ₀ ++ z :: w :: rest) = ρ₀ ++ w :: z :: rest := by
  induction ρ₀ with
  | nil => rfl
  | cons a ρ₀ ih => simp only [List.length_cons, List.cons_append, swapAdj, ih]

omit [SymmetricMonoidalBicategory B] in
/-- A cast is `HEq` to an identity. -/
private theorem heq_eqToHom_id_BB {X Y Z : B} (p : X = Y) (h : X = Z) : HEq (eqToHom p) (𝟙 Z) := by
  subst p; subst h; rfl

/-- A conjugated equation of 1-cells, solved for the conjugated cell. -/
private theorem eq_of_conj_BB {X Y Z W : B} (p : X = Y) (q : Z = W) {b : Y ⟶ Z} {R : X ⟶ W}
    (h : eqToHom p ≫ b ≫ eqToHom q = R) : b = eqToHom p.symm ≫ R ≫ eqToHom q.symm := by
  subst p; subst q; simpa using h

private theorem heq_arrWordCell_congr_BB (obj : Strand m → B) {σ σ' : List (Strand m)} (h : σ = σ') (w : List ℕ) :
    HEq (arrWordCell obj σ w) (arrWordCell obj σ' w) := by
  subst h; rfl

/-- Words concatenate, as an `HEq` of 1-cells (the cast form is `arrWordCell_append`). -/
private theorem heq_arrWordCell_append_BB (obj : Strand m → B) (σ : List (Strand m)) (w w' : List ℕ) :
    HEq (arrWordCell obj σ (w ++ w')) (arrWordCell obj σ w ≫ arrWordCell obj (applyWord σ w) w') := by
  induction w generalizing σ with
  | nil =>
    show HEq (arrWordCell obj σ w') (𝟙 _ ≫ arrWordCell obj σ w')
    rw [Category.id_comp]
  | cons k w ih =>
    show HEq (letterCell obj k σ ≫ arrWordCell obj (swapAdj k σ) (w ++ w'))
      ((letterCell obj k σ ≫ arrWordCell obj (swapAdj k σ) w) ≫ arrWordCell obj (applyWord (swapAdj k σ) w) w')
    rw [Category.assoc]
    exact heq_comp' rfl rfl (by rw [applyWord_append]) HEq.rfl (ih (swapAdj k σ))

/-- Re-nesting under one more strand: `U_A ⊗ ((U_z ⊗ g) ⊗ U_R)` is `U_{A ⊗ z} ⊗ (g ⊗ U_R)`. -/
private theorem heq_nest_BB {A A' z X Y R : B} (hA : A' = A ⊗ z) (g : X ⟶ Y) :
    HEq (𝟙 A ⊗ₘ ((𝟙 z ⊗ₘ g) ⊗ₘ 𝟙 R)) (𝟙 A' ⊗ₘ (g ⊗ₘ 𝟙 R)) := by
  subst hA
  refine (heq_tensorHom' rfl rfl (tensorObj_assoc z X R) (tensorObj_assoc z Y R) HEq.rfl
    (heq_tensorHom_assoc (𝟙 z) g (𝟙 R))).trans ?_
  refine (heq_tensorHom_assoc (𝟙 A) (𝟙 z) (g ⊗ₘ 𝟙 R)).symm.trans ?_
  rw [id_tensorHom_id]

/-- Re-nesting of the rest: `U_A ⊗ ((f ⊗ U_R) ⊗ U_S)` is `U_A ⊗ (f ⊗ U_{R ⊗ S})`. -/
private theorem heq_rest_BB {A X Y R S T' : B} (hT : T' = R ⊗ S) (f : X ⟶ Y) :
    HEq (𝟙 A ⊗ₘ ((f ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) (𝟙 A ⊗ₘ (f ⊗ₘ 𝟙 T')) := by
  subst hT
  refine heq_tensorHom' rfl rfl (tensorObj_assoc X R S) (tensorObj_assoc Y R S) HEq.rfl ?_
  refine (heq_tensorHom_assoc f (𝟙 R) (𝟙 S)).trans ?_
  rw [id_tensorHom_id]

/-- The letter at the depth of `ρ₀` on `ρ₀ ++ z :: w :: rest` is the crossing of `z`, `w` under `ρ₀` and over `rest`
(`letterCell` nests under `ρ₀` by its `k + 1` clause; at the bottom its associators are casts). -/
private theorem heq_letterCell_append_BB (obj : Strand m → B) (ρ₀ : List (Strand m)) (z w : Strand m)
    (rest : List (Strand m)) :
    HEq (letterCell obj ρ₀.length (ρ₀ ++ z :: w :: rest))
      (𝟙 (tensorStrands obj ρ₀) ⊗ₘ (braid (obj z) (obj w) ⊗ₘ 𝟙 (tensorStrands obj rest))) := by
  induction ρ₀ with
  | nil =>
    show HEq (assocInv (obj z) (obj w) (tensorStrands obj rest) ≫
        (braid (obj z) (obj w) ⊗ₘ 𝟙 (tensorStrands obj rest)) ≫ assoc (obj w) (obj z) (tensorStrands obj rest))
      (𝟙 (unitObj B) ⊗ₘ (braid (obj z) (obj w) ⊗ₘ 𝟙 (tensorStrands obj rest)))
    rw [assoc_eqToHom, assocInv_eqToHom]
    exact ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans (heq_id_unit_tensorHom _).symm
  | cons a ρ₀ ih =>
    show HEq (𝟙 (obj a) ⊗ₘ letterCell obj ρ₀.length (ρ₀ ++ z :: w :: rest))
      (𝟙 (obj a ⊗ tensorStrands obj ρ₀) ⊗ₘ (braid (obj z) (obj w) ⊗ₘ 𝟙 (tensorStrands obj rest)))
    rw [← id_tensorHom_id (obj a) (tensorStrands obj ρ₀)]
    refine HEq.trans ?_ (heq_tensorHom_assoc (𝟙 (obj a)) (𝟙 (tensorStrands obj ρ₀)) _).symm
    refine heq_tensorHom' rfl rfl ?_ ?_ HEq.rfl ih
    · simp only [tensorStrands_append, tensorStrands_cons_BB, tensorObj_assoc]
    · rw [swapAdj_append_BB]; simp only [tensorStrands_append, tensorStrands_cons_BB, tensorObj_assoc]

/-- One strand `w` moved down through the block `σ₁` (the `hexS` splittings, bottom strand of `σ₁` first), under `ρ₀` and over
`rest`: a word with its arrangement and its 1-cell. -/
private theorem exists_word_moveDown_BB (obj : Strand m → B) (σ₁ : List (Strand m)) :
    ∀ (ρ₀ : List (Strand m)) (w : Strand m) (rest : List (Strand m)),
      ∃ v : List ℕ, applyWord (ρ₀ ++ (σ₁ ++ (w :: rest))) v = ρ₀ ++ (w :: (σ₁ ++ rest)) ∧
        HEq (𝟙 (tensorStrands obj ρ₀) ⊗ₘ (braid (tensorStrands obj σ₁) (obj w) ⊗ₘ 𝟙 (tensorStrands obj rest)))
          (arrWordCell obj (ρ₀ ++ (σ₁ ++ (w :: rest))) v) := by
  induction σ₁ with
  | nil =>
    intro ρ₀ w rest
    refine ⟨[], rfl, ?_⟩
    show HEq (𝟙 (tensorStrands obj ρ₀) ⊗ₘ (braid (unitObj B) (obj w) ⊗ₘ 𝟙 (tensorStrands obj rest)))
      (𝟙 (tensorStrands obj (ρ₀ ++ (w :: rest))))
    rw [braid_unit_fst, eqToHom_tensorHom_id, id_tensorHom_eqToHom]
    exact heq_eqToHom_id_BB _ (by simp only [tensorStrands_append, tensorStrands_cons_BB, unit_tensorObj])
  | cons z σ₁ ih =>
    intro ρ₀ w rest
    obtain ⟨v, hv, hheq⟩ := ih (ρ₀ ++ [z]) w rest
    have hσ : (ρ₀ ++ [z]) ++ (σ₁ ++ (w :: rest)) = ρ₀ ++ ((z :: σ₁) ++ (w :: rest)) := by simp
    have hτ : applyWord (ρ₀ ++ ((z :: σ₁) ++ (w :: rest))) v = ρ₀ ++ z :: w :: (σ₁ ++ rest) := by
      rw [← hσ, hv]; simp
    refine ⟨v ++ [ρ₀.length], ?_, ?_⟩
    · rw [applyWord_append, hτ, applyWord_singleton_BB, swapAdj_append_BB]; simp
    · -- the hexagon `S` at `(obj z, T σ₁, obj w)`: `b_{z ⊗ σ₁, w}` is `(z ⊗ b_{σ₁,w}) ⊙ (b_{z,w} ⊗ σ₁)` through casts
      have hS : braid (obj z ⊗ tensorStrands obj σ₁) (obj w) =
          eqToHom (tensorObj_assoc (obj z) (tensorStrands obj σ₁) (obj w)) ≫
            ((𝟙 (obj z) ⊗ₘ braid (tensorStrands obj σ₁) (obj w)) ≫
              eqToHom (tensorObj_assoc (obj z) (obj w) (tensorStrands obj σ₁)).symm ≫
              (braid (obj z) (obj w) ⊗ₘ 𝟙 (tensorStrands obj σ₁))) ≫
            eqToHom (tensorObj_assoc (obj w) (obj z) (tensorStrands obj σ₁)) := by
        have h0 : assocInv (obj z) (tensorStrands obj σ₁) (obj w) ≫ braid (obj z ⊗ tensorStrands obj σ₁) (obj w) ≫
            assocInv (obj w) (obj z) (tensorStrands obj σ₁) =
            (𝟙 (obj z) ⊗ₘ braid (tensorStrands obj σ₁) (obj w)) ≫ assocInv (obj z) (obj w) (tensorStrands obj σ₁) ≫
              (braid (obj z) (obj w) ⊗ₘ 𝟙 (tensorStrands obj σ₁)) := hexS_src_eq_tgt _ _ _
        simp only [assocInv_eqToHom] at h0
        exact eq_of_conj_BB _ _ h0
      rw [tensorStrands_cons_BB obj z σ₁, hS]
      simp only [comp_tensorHom_id, id_tensorHom_comp, eqToHom_tensorHom_id, id_tensorHom_eqToHom, Category.assoc]
      refine HEq.trans ?_ (heq_arrWordCell_append_BB obj _ v [ρ₀.length]).symm
      refine (eqToHom_comp_heq_iff _ _ _).2 ?_
      refine heq_comp' ?_ ?_ ?_ ?_ ?_
      · simp only [tensorStrands_append, tensorStrands_cons_BB, tensorObj_assoc, List.cons_append]
      · rw [hτ]; simp only [tensorStrands_append, tensorStrands_cons_BB, tensorObj_assoc]
      · rw [hτ, applyWord_singleton_BB, swapAdj_append_BB]
        simp only [tensorStrands_append, tensorStrands_cons_BB, tensorObj_assoc]
      · refine (heq_nest_BB ?_ _).trans (hheq.trans (heq_arrWordCell_congr_BB obj hσ v))
        simp only [tensorStrands_append, tensorStrands_cons_BB, tensorStrands_nil_BB, tensorObj_unit]
      · rw [hτ]
        refine (eqToHom_comp_heq_iff _ _ _).2 ?_
        refine (comp_eqToHom_heq_iff _ _ _).2 ?_
        show HEq _ (letterCell obj ρ₀.length (ρ₀ ++ z :: w :: (σ₁ ++ rest)) ≫ 𝟙 _)
        rw [Category.comp_id]
        exact (heq_rest_BB (tensorStrands_append obj σ₁ rest) _).trans
          (heq_letterCell_append_BB obj ρ₀ z w (σ₁ ++ rest)).symm

/-- The block braid split into letters: the `hexR` splittings peel the bottom strand of `σ₂`, which `exists_word_moveDown_BB` moves
down through `σ₁`; a word with its arrangement and its 1-cell. -/
private theorem exists_word_blockBraid_BB (obj : Strand m → B) (σ₁ σ₂ : List (Strand m)) :
    ∀ (ρ₀ ρ : List (Strand m)),
      ∃ v : List ℕ, applyWord (ρ₀ ++ (σ₁ ++ (σ₂ ++ ρ))) v = ρ₀ ++ (σ₂ ++ (σ₁ ++ ρ)) ∧
        HEq (𝟙 (tensorStrands obj ρ₀) ⊗ₘ (braid (tensorStrands obj σ₁) (tensorStrands obj σ₂) ⊗ₘ 𝟙 (tensorStrands obj ρ)))
          (arrWordCell obj (ρ₀ ++ (σ₁ ++ (σ₂ ++ ρ))) v) := by
  induction σ₂ with
  | nil =>
    intro ρ₀ ρ
    refine ⟨[], rfl, ?_⟩
    show HEq (𝟙 (tensorStrands obj ρ₀) ⊗ₘ (braid (tensorStrands obj σ₁) (unitObj B) ⊗ₘ 𝟙 (tensorStrands obj ρ)))
      (𝟙 (tensorStrands obj (ρ₀ ++ (σ₁ ++ ρ))))
    rw [braid_unit_snd, eqToHom_tensorHom_id, id_tensorHom_eqToHom]
    exact heq_eqToHom_id_BB _ (by simp only [tensorStrands_append, tensorObj_unit])
  | cons w σ₂ ih =>
    intro ρ₀ ρ
    obtain ⟨v₁, hv₁, hheq₁⟩ := exists_word_moveDown_BB obj σ₁ ρ₀ w (σ₂ ++ ρ)
    obtain ⟨v₂, hv₂, hheq₂⟩ := ih (ρ₀ ++ [w]) ρ
    have hv₁' : applyWord (ρ₀ ++ (σ₁ ++ ((w :: σ₂) ++ ρ))) v₁ = ρ₀ ++ (w :: (σ₁ ++ (σ₂ ++ ρ))) := hv₁
    have hσ : (ρ₀ ++ [w]) ++ (σ₁ ++ (σ₂ ++ ρ)) = applyWord (ρ₀ ++ (σ₁ ++ ((w :: σ₂) ++ ρ))) v₁ := by
      rw [hv₁']; simp
    refine ⟨v₁ ++ v₂, ?_, ?_⟩
    · rw [applyWord_append, ← hσ, hv₂]; simp
    · -- the hexagon `R` at `(T σ₁, obj w, T σ₂)`: `b_{σ₁, w ⊗ σ₂}` is `(b_{σ₁,w} ⊗ σ₂) ⊙ (w ⊗ b_{σ₁,σ₂})` through casts
      have hR : braid (tensorStrands obj σ₁) (obj w ⊗ tensorStrands obj σ₂) =
          eqToHom (tensorObj_assoc (tensorStrands obj σ₁) (obj w) (tensorStrands obj σ₂)).symm ≫
            ((braid (tensorStrands obj σ₁) (obj w) ⊗ₘ 𝟙 (tensorStrands obj σ₂)) ≫
              eqToHom (tensorObj_assoc (obj w) (tensorStrands obj σ₁) (tensorStrands obj σ₂)) ≫
              (𝟙 (obj w) ⊗ₘ braid (tensorStrands obj σ₁) (tensorStrands obj σ₂))) ≫
            eqToHom (tensorObj_assoc (obj w) (tensorStrands obj σ₂) (tensorStrands obj σ₁)).symm := by
        have h0 : assoc (tensorStrands obj σ₁) (obj w) (tensorStrands obj σ₂) ≫
            braid (tensorStrands obj σ₁) (obj w ⊗ tensorStrands obj σ₂) ≫
              assoc (obj w) (tensorStrands obj σ₂) (tensorStrands obj σ₁) =
            (braid (tensorStrands obj σ₁) (obj w) ⊗ₘ 𝟙 (tensorStrands obj σ₂)) ≫
              assoc (obj w) (tensorStrands obj σ₁) (tensorStrands obj σ₂) ≫
              (𝟙 (obj w) ⊗ₘ braid (tensorStrands obj σ₁) (tensorStrands obj σ₂)) := hexR_src_eq_tgt _ _ _
        simp only [assoc_eqToHom] at h0
        exact eq_of_conj_BB _ _ h0
      rw [tensorStrands_cons_BB obj w σ₂, hR]
      simp only [comp_tensorHom_id, id_tensorHom_comp, eqToHom_tensorHom_id, id_tensorHom_eqToHom, Category.assoc]
      refine HEq.trans ?_ (heq_arrWordCell_append_BB obj _ v₁ v₂).symm
      refine (eqToHom_comp_heq_iff _ _ _).2 ?_
      refine heq_comp' ?_ ?_ ?_ ?_ ?_
      · simp only [tensorStrands_append, tensorStrands_cons_BB, tensorObj_assoc, List.cons_append]
      · rw [← hσ]
        simp only [tensorStrands_append, tensorStrands_cons_BB, tensorObj_assoc, List.append_assoc, List.singleton_append]
      · rw [← hσ, hv₂]
        simp only [tensorStrands_append, tensorStrands_cons_BB, tensorObj_assoc, List.append_assoc, List.singleton_append]
      · exact (heq_rest_BB (tensorStrands_append obj σ₂ ρ) _).trans hheq₁
      · refine (eqToHom_comp_heq_iff _ _ _).2 ?_
        refine (comp_eqToHom_heq_iff _ _ _).2 ?_
        refine (heq_nest_BB ?_ _).trans (hheq₂.trans (heq_arrWordCell_congr_BB obj hσ v₂))
        simp only [tensorStrands_append, tensorStrands_cons_BB, tensorStrands_nil_BB, tensorObj_unit]

/-- **A block braid on an arrangement is a braid word** (for the cores' `brd` letters, G3/G1 2026-11-17; proof by G1 hand BB): the braiding of the
blocks `σ₁`, `σ₂` under the strands `ρ₀` and over the strands `ρ`, between the casts `h₁`, `h₂` (any proofs of the two bracketings).
PROOF: the strict hexagons (QS.1, `hexR_src_eq_tgt`/`hexS_src_eq_tgt`: `b_{X⊗Y,Z}` and `b_{X,Y⊗Z}` are the two-letter composites as
1-cells) split `b_{σ₁,σ₂}` into the `|σ₁|·|σ₂|` adjacent crossings of one strand of `σ₂` with one of `σ₁` — the word bubbling the strands
of `σ₂` below `σ₁` one by one, each by `moveToFrontWord`-type letters shifted by `|ρ₀|`; `braid_unit_fst/snd` for an empty block;
`tensorStrands_append`, `tensorObj_assoc` for the casts; `letterCell` nests under `ρ₀` by its `k + 1` clause. -/
theorem IsBraidWord.blockBraid (obj : Strand m → B) (ρ₀ σ₁ σ₂ ρ : List (Strand m))
    (h₁ : tensorStrands obj (ρ₀ ++ (σ₁ ++ (σ₂ ++ ρ))) =
      tensorStrands obj ρ₀ ⊗ ((tensorStrands obj σ₁ ⊗ tensorStrands obj σ₂) ⊗ tensorStrands obj ρ))
    (h₂ : tensorStrands obj ρ₀ ⊗ ((tensorStrands obj σ₂ ⊗ tensorStrands obj σ₁) ⊗ tensorStrands obj ρ) =
      tensorStrands obj (ρ₀ ++ (σ₂ ++ (σ₁ ++ ρ)))) :
    IsBraidWord obj (CategoryTheory.eqToHom h₁ ≫
      (𝟙 (tensorStrands obj ρ₀) ⊗ₘ (braid (tensorStrands obj σ₁) (tensorStrands obj σ₂) ⊗ₘ 𝟙 (tensorStrands obj ρ))) ≫
      CategoryTheory.eqToHom h₂) := by
  obtain ⟨v, hv, hheq⟩ := exists_word_blockBraid_BB obj σ₁ σ₂ ρ₀ ρ
  refine ⟨v, hv, ?_⟩
  rw [(conj_eqToHom_iff_heq _ _ h₁.symm (h₂.trans (congrArg (tensorStrands obj) hv).symm)).2 hheq]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

end Cattrace.MonoidalBicategory.NecklaceSigma
